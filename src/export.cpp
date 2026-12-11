#include "export.hpp"

#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <optional>

#include "json.hpp"

namespace cxxlean {

namespace {

using json::Kind;
using json::Ref;

// Ids may skip ahead, but not by more than this: a forged huge id must not
// make us allocate a huge table.
constexpr uint64_t kMaxGap = 1u << 16;

constexpr size_t kChunk = 4u << 20;

struct Failure {
  Verdict verdict;
  std::string message;
};

[[noreturn]] void reject(std::string msg) { throw Failure{Verdict::Reject, std::move(msg)}; }
[[noreturn]] void decline(std::string msg) { throw Failure{Verdict::Decline, std::move(msg)}; }

struct NameKey {
  NameKind kind;
  NameIdx pre;
  uint64_t payload;
  bool operator==(const NameKey&) const = default;
};

struct NameKeyHash {
  size_t operator()(const NameKey& k) const {
    uint64_t h = static_cast<uint64_t>(k.kind) * 0x9E3779B97F4A7C15ull;
    h ^= std::to_underlying(k.pre) + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2);
    h ^= k.payload + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2);
    return static_cast<size_t>(h);
  }
};

class Reader {
 public:
  explicit Reader(Export& out) : ex_(out) {
    ex_.names.push_back(NameNode{});  // canonical 0 = anonymous
    name_remap_.push_back(NameIdx::Anonymous);  // export id 0
    ex_.levels.push_back(LevelNode{});  // export id 0 = zero
    level_defined_.push_back(1);
  }

  void meta(Ref root) {
    Ref m = root.get("meta");
    if (!m.is(Kind::Object)) reject("first line is not a meta record");
    auto fmt = m.get("format").get("version").as_str();
    if (!fmt) reject("meta record has no format version");
    if (fmt->substr(0, 4) != "3.1.") decline("unsupported export format " + std::string(*fmt));
    if (auto v = m.get("lean").get("version").as_str()) ex_.lean_version = *v;
  }

  void record(Ref root) {
    if (!root.is(Kind::Object)) reject("record is not a JSON object");
    if (Ref id = root.get("in")) return name(root, id_of(id));
    if (Ref id = root.get("il")) return level(root, id_of(id));
    if (Ref id = root.get("ie")) return expr(root, id_of(id));
    if (Ref r = root.get("axiom")) return axiom(r);
    if (Ref r = root.get("def")) return definition(r);
    if (Ref r = root.get("thm")) return theorem(r);
    if (Ref r = root.get("opaque")) return opaque(r);
    if (Ref r = root.get("quot")) return quot(r);
    if (Ref r = root.get("inductive")) return inductive(r);
    if (root.get("meta")) reject("second meta record");
    decline("unknown record kind '" + std::string(root.first().key()) + "'");
  }

 private:
  // --- field helpers -------------------------------------------------------

  static uint64_t u64(Ref r, const char* what) {
    auto v = r.as_u64();
    if (!v) reject(std::string("field '") + what + "' is not a natural number");
    return *v;
  }

  static uint32_t u32(Ref r, const char* what) {
    uint64_t v = u64(r, what);
    if (v > UINT32_MAX) decline(std::string("field '") + what + "' is too large");
    return static_cast<uint32_t>(v);
  }

  static uint64_t id_of(Ref r) { return u64(r, "index"); }

  static bool flag(Ref obj, const char* key, bool dflt = false) {
    Ref r = obj.get(key);
    if (!r) return dflt;
    auto b = r.as_bool();
    if (!b) reject(std::string("field '") + key + "' is not a boolean");
    return *b;
  }

  static Ref field(Ref obj, const char* key) {
    Ref r = obj.get(key);
    if (!r) reject(std::string("missing field '") + key + "'");
    return r;
  }

  template <class T>
  static void make_room(std::vector<T>& table, std::vector<uint8_t>& defined, uint64_t id,
                        const char* what) {
    if (id < table.size()) {
      if (defined[id]) reject(std::string(what) + " index " + std::to_string(id) + " defined twice");
      return;
    }
    if (id - table.size() > kMaxGap)
      decline(std::string(what) + " index " + std::to_string(id) + " skips too far ahead");
    table.resize(id + 1);
    defined.resize(id + 1, 0);
  }

  NameIdx name_ref(uint64_t id) {
    if (id >= name_remap_.size() || name_remap_[id] == NameIdx::None)
      reject("undefined name index " + std::to_string(id));
    return name_remap_[id];
  }

  Idx level_ref(uint64_t id) {
    if (id >= level_defined_.size() || !level_defined_[id])
      reject("undefined level index " + std::to_string(id));
    return static_cast<Idx>(id);
  }

  Idx expr_ref(uint64_t id) {
    if (id >= expr_defined_.size() || !expr_defined_[id])
      reject("undefined expression index " + std::to_string(id));
    return static_cast<Idx>(id);
  }

  NameIdx name_field(Ref obj, const char* key) { return name_ref(u64(field(obj, key), key)); }
  Idx expr_field(Ref obj, const char* key) { return expr_ref(u64(field(obj, key), key)); }

  std::vector<NameIdx> name_list(Ref obj, const char* key, bool required = true) {
    std::vector<NameIdx> out;
    Ref arr = obj.get(key);
    if (!arr) {
      if (required) reject(std::string("missing field '") + key + "'");
      return out;
    }
    if (!arr.is(Kind::Array)) reject(std::string("field '") + key + "' is not an array");
    for (Ref e = arr.first(); e; e = e.next()) out.push_back(name_ref(u64(e, key)));
    return out;
  }

  // --- names, levels, expressions ------------------------------------------

  Idx intern_string(std::string_view s) {
    auto [it, fresh] = string_ids_.try_emplace(std::string(s), static_cast<uint32_t>(ex_.strings.size()));
    if (fresh) ex_.strings.emplace_back(s);
    return it->second;
  }

  void name(Ref root, uint64_t id) {
    if (id == 0) reject("name index 0 is reserved for the anonymous name");
    NameKey key{};
    if (Ref s = root.get("str")) {
      auto str = s.get("str").as_str();
      if (!str) reject("name component is not a string");
      key = {NameKind::Str, name_field(s, "pre"), intern_string(*str)};
    } else if (Ref n = root.get("num")) {
      key = {NameKind::Num, name_field(n, "pre"), u64(field(n, "i"), "i")};
    } else {
      reject("name record is neither str nor num");
    }
    if (id < name_remap_.size()) {
      if (name_remap_[id] != NameIdx::None) reject("name index " + std::to_string(id) + " defined twice");
    } else {
      if (id - name_remap_.size() > kMaxGap)
        decline("name index " + std::to_string(id) + " skips too far ahead");
      name_remap_.resize(id + 1, NameIdx::None);
    }
    auto [it, fresh] = name_ids_.try_emplace(key, NameIdx{static_cast<uint32_t>(ex_.names.size())});
    if (fresh) ex_.names.push_back(NameNode{key.kind, key.pre, key.payload});
    name_remap_[id] = it->second;
  }

  void level(Ref root, uint64_t id) {
    if (id == 0) reject("level index 0 is reserved for zero");
    LevelNode node;
    auto pair = [&](Ref arr) {
      if (!arr.is(Kind::Array) || arr.size() != 2) reject("max/imax level needs two arguments");
      node.a = level_ref(u64(arr.first(), "level"));
      node.b = level_ref(u64(arr.first().next(), "level"));
    };
    if (Ref r = root.get("succ")) {
      node.kind = LevelKind::Succ;
      node.a = level_ref(u64(r, "succ"));
    } else if (Ref r = root.get("max")) {
      node.kind = LevelKind::Max;
      pair(r);
    } else if (Ref r = root.get("imax")) {
      node.kind = LevelKind::IMax;
      pair(r);
    } else if (Ref r = root.get("param")) {
      node.kind = LevelKind::Param;
      node.a = std::to_underlying(name_ref(u64(r, "param")));
    } else {
      reject("unknown level record");
    }
    make_room(ex_.levels, level_defined_, id, "level");
    ex_.levels[id] = node;
    level_defined_[id] = 1;
  }

  static BinderInfo binder_info(Ref obj) {
    Ref r = obj.get("binderInfo");
    if (!r) return BinderInfo::Default;
    auto s = r.as_str();
    if (!s) reject("binderInfo is not a string");
    if (*s == "default") return BinderInfo::Default;
    if (*s == "implicit") return BinderInfo::Implicit;
    if (*s == "strictImplicit") return BinderInfo::StrictImplicit;
    if (*s == "instImplicit") return BinderInfo::InstImplicit;
    reject("unknown binderInfo '" + std::string(*s) + "'");
  }

  void expr(Ref root, uint64_t id) {
    ExprNode node;
    if (Ref r = root.get("app")) {  // first, as most nodes are applications
      node.kind = ExprKind::App;
      node.a = expr_field(r, "fn");
      node.b = expr_field(r, "arg");
    } else if (Ref r = root.get("bvar")) {
      node.kind = ExprKind::BVar;
      node.a = u32(r, "bvar");
    } else if (Ref r = root.get("sort")) {
      node.kind = ExprKind::Sort;
      node.a = level_ref(u64(r, "sort"));
    } else if (Ref r = root.get("const")) {
      node.kind = ExprKind::Const;
      node.a = std::to_underlying(name_field(r, "name"));
      Ref us = field(r, "us");
      if (!us.is(Kind::Array)) reject("field 'us' is not an array");
      node.b = static_cast<Idx>(ex_.extra.size());
      ex_.extra.push_back(0);  // the number of levels, counted below
      for (Ref u = us.first(); u; u = u.next()) ex_.extra.push_back(level_ref(u64(u, "us")));
      ex_.extra[node.b] = static_cast<Idx>(ex_.extra.size() - node.b - 1);
    } else if (Ref r = root.get("lam"); r || (r = root.get("forallE"))) {
      node.kind = root.get("lam") ? ExprKind::Lam : ExprKind::Pi;
      name_field(r, "name");  // checked, but not kept (ExprNode)
      node.a = expr_field(r, "type");
      node.b = expr_field(r, "body");
      node.bi = binder_info(r);
    } else if (Ref r = root.get("letE")) {
      node.kind = ExprKind::Let;
      name_field(r, "name");  // checked, but not kept (ExprNode)
      node.a = expr_field(r, "type");
      const Idx value = expr_field(r, "value"), body = expr_field(r, "body");
      node.b = static_cast<Idx>(ex_.extra.size());
      ex_.extra.push_back(value);
      ex_.extra.push_back(body);
    } else if (Ref r = root.get("proj")) {
      node.kind = ExprKind::Proj;
      const NameIdx sname = name_field(r, "typeName");
      const uint32_t idx = u32(field(r, "idx"), "idx");
      node.a = expr_field(r, "struct");
      node.b = static_cast<Idx>(ex_.extra.size());
      ex_.extra.push_back(std::to_underlying(sname));
      ex_.extra.push_back(idx);
    } else if (Ref r = root.get("natVal")) {
      auto s = r.as_str();
      if (!s || s->empty()) reject("natVal is not a decimal string");
      for (char c : *s)
        if (c < '0' || c > '9') reject("natVal is not a decimal string");
      node.kind = ExprKind::NatLit;
      node.a = static_cast<Idx>(ex_.nat_lits.size());
      ex_.nat_lits.emplace_back(std::string(*s), 10);
    } else if (Ref r = root.get("strVal")) {
      auto s = r.as_str();
      if (!s) reject("strVal is not a string");
      node.kind = ExprKind::StrLit;
      node.a = static_cast<Idx>(ex_.strings.size());
      ex_.strings.emplace_back(*s);
    } else if (Ref r = root.get("mdata")) {
      node.kind = ExprKind::MData;
      node.a = expr_field(r, "expr");
    } else {
      reject("unknown expression record");
    }
    make_room(ex_.exprs, expr_defined_, id, "expression");
    ex_.exprs[id] = node;
    ex_.set_info(static_cast<Idx>(id));
    expr_defined_[id] = 1;
  }

  // --- declarations ----------------------------------------------------------

  DeclIdx add_decl(Decl d) {
    const DeclIdx i{static_cast<uint32_t>(ex_.decls.size())};
    auto [it, fresh] = ex_.decl_by_name.try_emplace(d.name, i);
    if (!fresh) reject("duplicate declaration " + ex_.name_to_string(d.name));
    ex_.decls.push_back(std::move(d));
    return i;
  }

  Decl header(Ref r, DeclKind kind) {
    Decl d;
    d.kind = kind;
    d.name = name_field(r, "name");
    d.lparams = name_list(r, "levelParams");
    d.type = Unchecked(expr_field(r, "type"));
    return d;
  }

  void axiom(Ref r) {
    Decl d = header(r, DeclKind::Axiom);
    d.safety = flag(r, "isUnsafe") ? Safety::Unsafe : Safety::Safe;
    add_decl(std::move(d));
  }

  void definition(Ref r) {
    Decl d = header(r, DeclKind::Def);
    d.value = Unchecked(expr_field(r, "value"));
    d.all = name_list(r, "all", false);
    if (Ref h = r.get("hints")) {
      if (auto s = h.as_str()) {
        if (*s == "opaque") d.hint = HintKind::Opaque;
        else if (*s == "abbrev") d.hint = HintKind::Abbrev;
        else reject("unknown hints '" + std::string(*s) + "'");
      } else if (Ref reg = h.get("regular")) {
        d.hint = HintKind::Regular;
        d.height = u32(reg, "regular");
      } else {
        reject("unknown hints");
      }
    }
    if (Ref s = r.get("safety")) {
      auto v = s.as_str();
      if (!v) reject("safety is not a string");
      if (*v == "safe") d.safety = Safety::Safe;
      else if (*v == "unsafe") d.safety = Safety::Unsafe;
      else if (*v == "partial") d.safety = Safety::Partial;
      else reject("unknown safety '" + std::string(*v) + "'");
    }
    add_decl(std::move(d));
  }

  void theorem(Ref r) {
    Decl d = header(r, DeclKind::Thm);
    d.value = Unchecked(expr_field(r, "value"));
    d.all = name_list(r, "all", false);
    add_decl(std::move(d));
  }

  void opaque(Ref r) {
    Decl d = header(r, DeclKind::Opaque);
    d.value = Unchecked(expr_field(r, "value"));
    d.all = name_list(r, "all", false);
    d.safety = flag(r, "isUnsafe") ? Safety::Unsafe : Safety::Safe;
    add_decl(std::move(d));
  }

  void quot(Ref r) {
    Decl d = header(r, DeclKind::Quot);
    auto k = field(r, "kind").as_str();
    if (!k) reject("quot kind is not a string");
    if (*k == "type") d.quot = QuotKind::Type;
    else if (*k == "ctor") d.quot = QuotKind::Ctor;
    else if (*k == "lift") d.quot = QuotKind::Lift;
    else if (*k == "ind") d.quot = QuotKind::Ind;
    else reject("unknown quot kind '" + std::string(*k) + "'");
    add_decl(std::move(d));
  }

  static void each(Ref obj, const char* key, const std::function<void(Ref)>& f) {
    Ref arr = field(obj, key);
    if (!arr.is(Kind::Array)) reject(std::string("field '") + key + "' is not an array");
    for (Ref e = arr.first(); e; e = e.next()) f(e);
  }

  void inductive(Ref r) {
    uint32_t block = static_cast<uint32_t>(ex_.blocks.size());
    InductBlock b;
    // Names of the whole block first, so that types, constructors and
    // recursors may refer to each other.
    each(r, "types", [&](Ref t) {
      Decl d = header(t, DeclKind::Induct);
      d.block = block;
      d.num_params = u32(field(t, "numParams"), "numParams");
      d.num_indices = u32(field(t, "numIndices"), "numIndices");
      d.num_nested = t.get("numNested") ? u32(t.get("numNested"), "numNested") : 0;
      d.all = name_list(t, "all", false);
      d.ctors = name_list(t, "ctors");
      d.is_rec = flag(t, "isRec");
      d.is_reflexive = flag(t, "isReflexive");
      d.safety = flag(t, "isUnsafe") ? Safety::Unsafe : Safety::Safe;
      b.types.push_back(add_decl(std::move(d)));
    });
    each(r, "ctors", [&](Ref c) {
      Decl d = header(c, DeclKind::Ctor);
      d.block = block;
      d.induct = name_field(c, "induct");
      d.cidx = u32(field(c, "cidx"), "cidx");
      d.num_params = u32(field(c, "numParams"), "numParams");
      d.num_fields = u32(field(c, "numFields"), "numFields");
      d.safety = flag(c, "isUnsafe") ? Safety::Unsafe : Safety::Safe;
      b.ctors.push_back(add_decl(std::move(d)));
    });
    each(r, "recs", [&](Ref c) {
      Decl d = header(c, DeclKind::Rec);
      d.block = block;
      d.all = name_list(c, "all", false);
      d.num_params = u32(field(c, "numParams"), "numParams");
      d.num_indices = u32(field(c, "numIndices"), "numIndices");
      d.num_motives = u32(field(c, "numMotives"), "numMotives");
      d.num_minors = u32(field(c, "numMinors"), "numMinors");
      d.k = flag(c, "k");
      d.safety = flag(c, "isUnsafe") ? Safety::Unsafe : Safety::Safe;
      each(c, "rules", [&](Ref rule) {
        d.rules.push_back(RecRule{name_field(rule, "ctor"), u32(field(rule, "nfields"), "nfields"),
                                  Unchecked(expr_field(rule, "rhs"))});
      });
      b.recs.push_back(add_decl(std::move(d)));
    });
    if (b.types.empty()) reject("inductive block without types");
    ex_.blocks.push_back(std::move(b));
  }

  Export& ex_;
  std::vector<NameIdx> name_remap_;  // export id -> ours
  std::unordered_map<NameKey, NameIdx, NameKeyHash> name_ids_;
  std::unordered_map<std::string, uint32_t> string_ids_;
  std::vector<uint8_t> level_defined_;
  std::vector<uint8_t> expr_defined_;
};

}  // namespace

std::string Export::name_to_string(NameIdx name) const {
  if (std::to_underlying(name) >= names.size()) return "<invalid name>";
  std::vector<NameIdx> parts;
  for (NameIdx n = name; n != NameIdx::Anonymous; n = this->name(n).pre) parts.push_back(n);
  if (parts.empty()) return "[anonymous]";
  std::string out;
  for (auto it = parts.rbegin(); it != parts.rend(); ++it) {
    if (!out.empty()) out += '.';
    const NameNode& node = this->name(*it);
    if (node.kind == NameKind::Str)
      out += strings[node.payload];
    else
      out += std::to_string(node.payload);
  }
  return out;
}

void poisoned_read(const char* what, size_t i, size_t size) {
  std::fprintf(stderr, "poisoned read: node %zu is %s (table size %zu)\n", i, what, size);
  std::abort();
}

void poison_failed(const char* what) {
  std::fprintf(stderr, "poisoned build check failed: %s\n", what);
  std::abort();
}

void Export::set_info(Idx e) {
  ExprNode& n = exprs[e];
  // Under a binder, bvar 0 is bound, so the body's range counts one less.
  auto under = [](uint32_t r) { return r > 0 ? r - 1 : 0; };
  auto range = [&](Idx c) { return loose_bvar_range(c); };
  auto fvar = [&](Idx c) { return has_fvar(c); };
  auto param = [&](Idx c) { return has_param(c); };
  uint32_t r = 0;
  bool f = false, p = false;
  switch (n.kind) {
    case ExprKind::BVar: r = n.a == UINT32_MAX ? UINT32_MAX : n.a + 1; break;
    case ExprKind::FVar: f = true; break;
    case ExprKind::Sort: p = level_has_param(n.a); break;
    case ExprKind::Const:
      for (Idx i = 1; i <= extra[n.b] && !p; ++i) p = level_has_param(extra[n.b + i]);
      break;
    case ExprKind::App:
      r = std::max(range(n.a), range(n.b));
      f = fvar(n.a) || fvar(n.b);
      p = param(n.a) || param(n.b);
      break;
    case ExprKind::Lam:
    case ExprKind::Pi:
      r = std::max(range(n.a), under(range(n.b)));
      f = fvar(n.a) || fvar(n.b);
      p = param(n.a) || param(n.b);
      break;
    case ExprKind::Let: {
      const Idx value = extra[n.b], body = extra[n.b + 1];
      r = std::max({range(n.a), range(value), under(range(body))});
      f = fvar(n.a) || fvar(value) || fvar(body);
      p = param(n.a) || param(value) || param(body);
      break;
    }
    case ExprKind::Proj:
    case ExprKind::MData:
      r = range(n.a);
      f = fvar(n.a);
      p = param(n.a);
      break;
    default: break;  // literals
  }
  if (r >= kRangeMask) {
    wide_ranges[e] = r;
    r = kRangeMask;
  }
  n.info = static_cast<uint16_t>(r | (f ? kHasFVar : 0) | (p ? kHasParam : 0));
}

bool Export::level_has_param(Idx l) const {
  const LevelNode& n = levels[l];
  switch (n.kind) {
    case LevelKind::Zero: return false;
    case LevelKind::Param: return true;
    case LevelKind::Succ: return level_has_param(n.a);
    case LevelKind::Max:
    case LevelKind::IMax: return level_has_param(n.a) || level_has_param(n.b);
  }
  return false;
}

ReadResult read_export(int fd, Export& out) {
  Reader reader(out);
  json::Doc doc;
  std::string err;
  uint64_t line_no = 0;
  bool seen_meta = false;
  auto handle = [&](std::string_view line) -> std::optional<ReadResult> {
    ++line_no;
    if (line.find_first_not_of(" \t\r") == std::string_view::npos) return std::nullopt;
    if (!doc.parse(line, err)) return ReadResult{Verdict::Reject, "malformed JSON: " + err, line_no};
    if (!seen_meta) {
      reader.meta(doc.root());
      seen_meta = true;
    } else {
      reader.record(doc.root());
    }
    return std::nullopt;
  };

  // Read in fixed-size chunks, so that the input never has to be resident as
  // a whole. A line longer than the buffer makes the buffer grow.
  std::vector<char> buf(kChunk);
  size_t have = 0;  // bytes in buf
  try {
    while (true) {
      if (have == buf.size()) buf.resize(buf.size() * 2);
      ssize_t n = ::read(fd, buf.data() + have, buf.size() - have);
      if (n < 0) {
        if (errno == EINTR) continue;
        return {Verdict::Error, std::string("read failed: ") + std::strerror(errno), line_no};
      }
      bool eof = n == 0;
      have += static_cast<size_t>(n);
      std::string_view text(buf.data(), have);
      size_t pos = 0;
      while (true) {
        size_t nl = text.find('\n', pos);
        if (nl == std::string_view::npos) break;
        if (auto r = handle(text.substr(pos, nl - pos))) return *r;
        pos = nl + 1;
      }
      if (eof) {
        if (pos < have)
          if (auto r = handle(text.substr(pos))) return *r;
        break;
      }
      std::memmove(buf.data(), buf.data() + pos, have - pos);
      have -= pos;
    }
  } catch (Failure& f) {
    return {f.verdict, std::move(f.message), line_no};
  }
  if (!seen_meta) return {Verdict::Reject, "empty input", 0};
  return {};
}

}  // namespace cxxlean
