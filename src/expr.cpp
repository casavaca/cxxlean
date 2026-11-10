#include "expr.hpp"

#include <algorithm>
#include <functional>
#include <stdexcept>
#include <unordered_map>

namespace cxxlean {

// Hash-consing (intern.hpp): a node with the content of one made earlier in
// this declaration is that node. A Const's universe arguments and a NatLit's
// digits live in side tables, so those two compare by what the tables hold.
uint64_t Exprs::node_hash(const ExprNode& n) const {
  const uint64_t tag = static_cast<uint64_t>(n.kind) | static_cast<uint64_t>(n.bi) << 8;
  switch (n.kind) {
    case ExprKind::Const: {
      uint64_t h = mix(tag, n.a);
      for (Idx i = 0; i < n.c; ++i) h = mix(h, ex_.level_lists[n.b + i]);
      return h;
    }
    case ExprKind::NatLit: return mix(tag, std::hash<std::string>{}(ex_.nat_lits[n.a]));
    default:  // most nodes, App above all: the four fields in one go
      return hash3((uint64_t{n.a} << 32) | n.b, (uint64_t{n.c} << 32) | n.d, tag);
  }
}

bool Exprs::same_node(const ExprNode& n, Idx other) const {
  const ExprNode& m = ex_.exprs[other];
  if (m.kind != n.kind || m.bi != n.bi) return false;
  switch (n.kind) {
    case ExprKind::Const:
      if (m.a != n.a || m.c != n.c) return false;
      for (Idx i = 0; i < n.c; ++i)
        if (ex_.level_lists[m.b + i] != ex_.level_lists[n.b + i]) return false;
      return true;
    case ExprKind::NatLit: return ex_.nat_lits[m.a] == ex_.nat_lits[n.a];
    default: return m.a == n.a && m.b == n.b && m.c == n.c && m.d == n.d;
  }
}

Idx Exprs::push(const ExprNode& n) {
  const uint64_t h = node_hash(n);
  if (const Idx old = interned_.find(h, [&](Idx o) { return same_node(n, o); }); old != kNone) return old;
  if (ex_.exprs.size() >= limit_) throw TooManyTerms();
  ex_.exprs.push_back(n);
  const Idx i = static_cast<Idx>(ex_.exprs.size() - 1);
  ex_.set_info(i);
  interned_.insert(h, i);
  return i;
}

Idx Exprs::bvar(uint32_t i) { return push({.kind = ExprKind::BVar, .a = i}); }
Idx Exprs::fvar(Idx id) { return push({.kind = ExprKind::FVar, .a = id}); }
Idx Exprs::nat_lit(const std::string& digits) {
  const size_t before = ex_.exprs.size();
  ex_.nat_lits.push_back(digits);
  const Idx r = push({.kind = ExprKind::NatLit, .a = static_cast<Idx>(ex_.nat_lits.size() - 1)});
  if (ex_.exprs.size() == before) ex_.nat_lits.pop_back();  // an earlier node: its digits suffice
  return r;
}
Idx Exprs::sort(Idx level) { return push({.kind = ExprKind::Sort, .a = level}); }
Idx Exprs::constant(Idx name, const std::vector<Idx>& levels) {
  const size_t before = ex_.exprs.size();
  const Idx first = static_cast<Idx>(ex_.level_lists.size());
  ex_.level_lists.insert(ex_.level_lists.end(), levels.begin(), levels.end());
  const Idx r = push({.kind = ExprKind::Const, .a = name, .b = first, .c = static_cast<Idx>(levels.size())});
  if (ex_.exprs.size() == before) ex_.level_lists.resize(first);  // an earlier node has these levels
  return r;
}

Idx Exprs::app(Idx f, Idx arg) { return push({.kind = ExprKind::App, .a = f, .b = arg}); }

Idx Exprs::binder(ExprKind kind, Idx name, Idx type, Idx body, BinderInfo bi) {
  return push({.kind = kind, .bi = bi, .a = name, .b = type, .c = body});
}

Idx Exprs::proj(Idx sname, uint32_t idx, Idx e) { return push({.kind = ExprKind::Proj, .a = sname, .b = idx, .c = e}); }

Idx Exprs::let(Idx name, Idx type, Idx value, Idx body) {
  return push({.kind = ExprKind::Let, .a = name, .b = type, .c = value, .d = body});
}

Idx Exprs::push_local(Idx name, Idx type, Idx value, BinderInfo info) {
  locals_.push_back(Local{name, type, value, info});
  return fvar(static_cast<Idx>(locals_.size() - 1));
}

// Both rewrites below walk the term once, keeping track of `depth`, the
// number of binders between the root and the current node. They remember
// what they did for each (node, depth), because terms share subterms: a
// proof can mention the same subterm a million times, and walking it a
// million times would be hopeless.

std::vector<Idx> Exprs::get_app_args(Idx e) const {
  std::vector<Idx> args;
  while (kind(e) == ExprKind::App) {
    args.push_back(ex_.exprs[e].b);
    e = ex_.exprs[e].a;
  }
  std::reverse(args.begin(), args.end());  // collected from the last argument back
  return args;
}

Idx Exprs::instantiate_rev(Idx body, uint32_t n, const Idx* s) {
  if (n == 0) return body;
  inst_s_ = s;
  inst_n_ = n;
  inst_done_.reset();
  const Idx r = instantiate_go(body, 0);
  if constexpr (kPoison) {
    // The test build checks the shortcut against the definition: the values
    // are closed, and putting them in all at once is putting them in one at
    // a time, the innermost binder's first. Hash-consing makes the two
    // results the same node.
    for (uint32_t i = 0; i < n; ++i)
      if (loose_bvar_range(s[i]) != 0) poison_failed("instantiate_rev: a value has a loose bvar");
    if (n > 1) {
      Idx one = body;
      for (uint32_t i = n; i-- > 0;) one = instantiate(one, s[i]);
      if (one != r) poison_failed("instantiate_rev differs from instantiating one at a time");
    }
  }
  return r;
}

Idx Exprs::instantiate_go(Idx e, uint32_t depth) {
  // No bvar in `e` reaches past `depth` binders: nothing to replace.
  if (loose_bvar_range(e) <= depth) return e;
  const uint64_t key = (uint64_t{e} << 32) | depth;
  if (const Idx* r = inst_done_.find(key)) return *r;
  ExprNode n = ex_.exprs[e];
  Idx r;
  switch (n.kind) {
    case ExprKind::BVar:
      // `bvar depth` … `bvar (depth + n - 1)` are the variables being
      // replaced. A larger index points past them, at a binder that is now
      // n closer.
      r = n.a - depth < inst_n_ ? inst_s_[inst_n_ - 1 - (n.a - depth)] : bvar(n.a - inst_n_);
      break;
    case ExprKind::App: {
      const Idx f = instantiate_go(n.a, depth);
      r = app(f, instantiate_go(n.b, depth));
      break;
    }
    case ExprKind::Lam:
    case ExprKind::Pi: {
      const Idx t = instantiate_go(n.b, depth);
      r = binder(n.kind, n.a, t, instantiate_go(n.c, depth + 1), n.bi);
      break;
    }
    case ExprKind::Let:
      n.b = instantiate_go(n.b, depth);
      n.c = instantiate_go(n.c, depth);
      n.d = instantiate_go(n.d, depth + 1);
      r = push(n);
      break;
    case ExprKind::Proj:
      n.c = instantiate_go(n.c, depth);
      r = push(n);
      break;
    case ExprKind::MData: r = instantiate_go(n.a, depth); break;
    default: throw std::logic_error("instantiate: node without loose bvars");
  }
  inst_done_.insert(key, r);
  return r;
}

Idx Exprs::abstract(Idx e, uint32_t n, const Idx* fvars) {
  if (n == 0) return e;
  abs_n_ = n;
  abs_pos_.reset();
  for (uint32_t i = 0; i < n; ++i) abs_pos_.insert(fvar_id(fvars[i]), i);
  abs_done_.reset();
  const Idx r = abstract_go(e, 0);
  if constexpr (kPoison) {
    // The test build checks that instantiate_rev undoes it, on a closed e.
    if (loose_bvar_range(e) != 0) poison_failed("abstract: the term has a loose bvar");
    const std::vector<Idx> vars(fvars, fvars + n);  // instantiate_rev may be handed the same array
    if (instantiate_rev(r, n, vars.data()) != e) poison_failed("instantiate_rev does not undo abstract");
  }
  return r;
}

Idx Exprs::abstract_go(Idx e, uint32_t depth) {
  if (!has_fvar(e)) return e;
  const uint64_t key = (uint64_t{e} << 32) | depth;
  if (const Idx* r = abs_done_.find(key)) return *r;
  ExprNode n = ex_.exprs[e];
  Idx r;
  switch (n.kind) {
    // Under `depth` binders, the binder of fvars[i] is `bvar (depth + n - 1 - i)`.
    case ExprKind::FVar: {
      const Idx* i = abs_pos_.find(n.a);
      r = i ? bvar(depth + abs_n_ - 1 - *i) : e;
      break;
    }
    case ExprKind::App: {
      const Idx f = abstract_go(n.a, depth);
      r = app(f, abstract_go(n.b, depth));
      break;
    }
    case ExprKind::Lam:
    case ExprKind::Pi: {
      const Idx t = abstract_go(n.b, depth);
      r = binder(n.kind, n.a, t, abstract_go(n.c, depth + 1), n.bi);
      break;
    }
    case ExprKind::Let:
      n.b = abstract_go(n.b, depth);
      n.c = abstract_go(n.c, depth);
      n.d = abstract_go(n.d, depth + 1);
      r = push(n);
      break;
    case ExprKind::Proj:
      n.c = abstract_go(n.c, depth);
      r = push(n);
      break;
    case ExprKind::MData: r = abstract_go(n.a, depth); break;
    default: r = e;
  }
  abs_done_.insert(key, r);
  return r;
}

Idx Exprs::instantiate_lparams(Idx e, const std::vector<Idx>& ps, const std::vector<Idx>& us,
                               Levels& lv) {
  if (ps.empty()) return e;
  // Universe parameters are not bound by binders, so there is no depth here,
  // and a node maps to the same result wherever it occurs.
  lp_ps_ = &ps;
  lp_us_ = &us;
  lp_lv_ = &lv;
  lp_done_.reset();
  return instantiate_lparams_go(e);
}

Idx Exprs::instantiate_lparams_go(Idx e) {
  if (const Idx* r = lp_done_.find(e)) return *r;
  ExprNode n = ex_.exprs[e];
  const std::vector<Idx>&ps = *lp_ps_, &us = *lp_us_;
  Idx r = e;  // a node is copied only when something under it changed
  switch (n.kind) {
    case ExprKind::Sort:
      if (Idx l = lp_lv_->instantiate(n.a, ps, us); l != n.a) r = sort(l);
      break;
    case ExprKind::Const: {
      std::vector<Idx> levels = const_levels(e);
      bool changed = false;
      for (Idx& l : levels) {
        Idx m = lp_lv_->instantiate(l, ps, us);
        changed |= m != l;
        l = m;
      }
      if (changed) r = constant(n.a, levels);
      break;
    }
    case ExprKind::App: {
      Idx f = instantiate_lparams_go(n.a), a = instantiate_lparams_go(n.b);
      if (f != n.a || a != n.b) r = app(f, a);
      break;
    }
    case ExprKind::Lam:
    case ExprKind::Pi: {
      Idx t = instantiate_lparams_go(n.b), b = instantiate_lparams_go(n.c);
      if (t != n.b || b != n.c) r = binder(n.kind, n.a, t, b, n.bi);
      break;
    }
    case ExprKind::Let: {
      Idx t = instantiate_lparams_go(n.b), v = instantiate_lparams_go(n.c), b = instantiate_lparams_go(n.d);
      if (t != n.b || v != n.c || b != n.d) {
        n.b = t;
        n.c = v;
        n.d = b;
        r = push(n);
      }
      break;
    }
    case ExprKind::Proj:
      if (Idx s = instantiate_lparams_go(n.c); s != n.c) {
        n.c = s;
        r = push(n);
      }
      break;
    case ExprKind::MData: r = instantiate_lparams_go(n.a); break;
    default: break;  // BVar, FVar, literals: no levels inside
  }
  lp_done_.insert(e, r);
  return r;
}

// Forgets the wide ranges (Export::wide_ranges) of nodes from `from` on.
void Exprs::drop_wide_ranges(size_t from) {
  for (auto it = ex_.wide_ranges.begin(); it != ex_.wide_ranges.end();)
    it = it->first >= from ? ex_.wide_ranges.erase(it) : std::next(it);
}

void Exprs::truncate(const Mark& m) {
  high_water_ = std::max(high_water_, ex_.exprs.size());
  if (!kPoison) {
    ex_.exprs.resize(m.exprs);
  } else {
    // The dropped nodes stay, dead, so that an index kept past its
    // declaration reads a dead node in the next ones. When they fill
    // kPoisonRoom, the table goes back to the first mark truncate saw, and
    // a stale index across that one declaration goes unseen.
    if (poison_floor_.exprs == SIZE_MAX) poison_floor_ = m;
    if (ex_.exprs.size() - poison_floor_.exprs < kPoisonRoom) {
      for (size_t e = m.exprs; e < ex_.exprs.size(); ++e) kill(ex_.exprs.raw(e));
    } else {
      ex_.exprs.resize(poison_floor_.exprs);
      if (struct_hash_.size() > poison_floor_.exprs) struct_hash_.resize(poison_floor_.exprs);
    }
  }
  interned_.reset();
  ex_.level_lists.resize(m.level_lists);
  ex_.nat_lits.resize(m.nat_lits);
  locals_.resize(m.locals);
  drop_wide_ranges(m.exprs);
  if (struct_hash_.size() > m.exprs) struct_hash_.resize(m.exprs);
  equal_.reset();
}

namespace {
// The children of a node: the fields that are nodes themselves.
int children(const ExprNode& n, Idx out[3]) {
  switch (n.kind) {
    case ExprKind::App: out[0] = n.a, out[1] = n.b; return 2;
    case ExprKind::Lam:
    case ExprKind::Pi: out[0] = n.b, out[1] = n.c; return 2;
    case ExprKind::Let: out[0] = n.b, out[1] = n.c, out[2] = n.d; return 3;
    case ExprKind::Proj: out[0] = n.c; return 1;
    case ExprKind::MData: out[0] = n.a; return 1;
    default: return 0;
  }
}
void set_children(ExprNode& n, const Idx in[3]) {
  switch (n.kind) {
    case ExprKind::App: n.a = in[0], n.b = in[1]; break;
    case ExprKind::Lam:
    case ExprKind::Pi: n.b = in[0], n.c = in[1]; break;
    case ExprKind::Let: n.b = in[0], n.c = in[1], n.d = in[2]; break;
    case ExprKind::Proj: n.c = in[0]; break;
    case ExprKind::MData: n.a = in[0]; break;
    default: break;
  }
}
}  // namespace

// A node is made after its children, so it has a larger Idx than they do.
// Hence (1) only nodes at or past the mark need walking, and (2) copying the
// kept nodes in Idx order copies every child before its parent.
bool Exprs::compact(const Mark& m, const std::vector<Idx*>& roots, Relocation& moved,
                    const std::vector<std::pair<Idx, Idx>>& ephemerons) {
  const Idx base = static_cast<Idx>(m.exprs);
  const size_t end = ex_.exprs.size();
  moved.base_ = base;
  moved.to_ = kPoison ? static_cast<Idx>(end) : base;  // poisoned: no index is reused
  moved.kept_.assign((end - base + 63) / 64, 0);

  // 1. Mark what the roots reach.
  auto is_kept = [&](Idx e) {
    return e < base || (moved.kept_[(e - base) / 64] >> ((e - base) % 64) & 1);
  };
  std::vector<Idx> todo;
  auto mark = [&] {  // what todo reaches; false at a variable made after m
    while (!todo.empty()) {
      const Idx e = todo.back();
      todo.pop_back();
      if (is_kept(e)) continue;
      moved.kept_[(e - base) / 64] |= uint64_t{1} << ((e - base) % 64);
      const ExprNode& n = ex_.exprs[e];
      if (n.kind == ExprKind::FVar && n.a >= m.locals) return false;
      Idx c[3];
      for (int i = 0, k = children(n, c); i < k; ++i) todo.push_back(c[i]);
    }
    return true;
  };
  for (Idx* r : roots) todo.push_back(*r);
  if (!mark()) return false;
  // Then what the caches reach from a kept key: an entry's answer is kept
  // as long as its question is (an "ephemeron"). A value kept this way may
  // keep the key of another entry, so this goes on until nothing changes.
  for (bool more = true; more;) {
    more = false;
    for (const auto& [k, v] : ephemerons)
      if (is_kept(k) && !is_kept(v)) todo.push_back(v), more = true;
    if (!mark()) return false;
  }
  moved.rank_.resize(moved.kept_.size());
  uint32_t count = 0;
  for (size_t w = 0; w < moved.kept_.size(); ++w) {
    moved.rank_[w] = count;
    count += static_cast<uint32_t>(__builtin_popcountll(moved.kept_[w]));
  }
  moved.kept_count_ = count;

  // 2. Copy the kept nodes out, with what their side tables hold.
  std::vector<ExprNode> kept;
  std::vector<Idx> kept_levels;
  std::vector<std::string> kept_digits;
  kept.reserve(count);
  for (Idx e = base; e < end; ++e) {
    if (moved(e) == kNone) continue;
    ExprNode n = ex_.exprs[e];
    if (n.kind == ExprKind::Const) {
      const Idx first = static_cast<Idx>(kept_levels.size());
      kept_levels.insert(kept_levels.end(), ex_.level_lists.begin() + n.b, ex_.level_lists.begin() + n.b + n.c);
      n.b = first;
    } else if (n.kind == ExprKind::NatLit) {
      kept_digits.push_back(ex_.nat_lits[n.a]);
      n.a = static_cast<Idx>(kept_digits.size() - 1);
    }
    Idx c[3];
    const int k = children(n, c);
    for (int i = 0; i < k; ++i) c[i] = moved(c[i]);
    set_children(n, c);
    kept.push_back(n);
  }

  // 3. Take every node past the mark out of the hash-consing index, and drop
  // them all. (Poisoned, they stay as dead nodes; the dead ones left by an
  // earlier compaction are out of the index already.)
  high_water_ = std::max(high_water_, end);
  for (size_t e = base; e < end; ++e)
    if (!is_dead(ex_.exprs.raw(e))) interned_.erase(node_hash(ex_.exprs[e]), static_cast<Idx>(e));
  if (kPoison) {
    for (size_t e = base; e < end; ++e) kill(ex_.exprs.raw(e));
  } else {
    ex_.exprs.resize(base);
  }
  ex_.level_lists.resize(m.level_lists);
  ex_.nat_lits.resize(m.nat_lits);
  locals_.resize(m.locals);
  drop_wide_ranges(base);
  if (struct_hash_.size() > base) struct_hash_.resize(base);

  // 4. Put the kept nodes back, in the same order: node i lands at to_ + i.
  for (ExprNode n : kept) {
    if (n.kind == ExprKind::Const) {
      const Idx first = static_cast<Idx>(ex_.level_lists.size());
      ex_.level_lists.insert(ex_.level_lists.end(), kept_levels.begin() + n.b, kept_levels.begin() + n.b + n.c);
      n.b = first;
    } else if (n.kind == ExprKind::NatLit) {
      ex_.nat_lits.push_back(std::move(kept_digits[n.a]));
      n.a = static_cast<Idx>(ex_.nat_lits.size() - 1);
    }
    if (push(n) != ex_.exprs.size() - 1) throw std::logic_error("compact: a kept node was already there");
  }

  // 5. What points at nodes: the roots, and is_equal's memo.
  for (Idx* r : roots) *r = moved(*r);
  std::vector<uint64_t> equal;
  equal_.for_each([&](uint64_t key, Idx) {
    const Idx a = moved(static_cast<Idx>(key >> 32)), b = moved(static_cast<Idx>(key));
    if (a != kNone && b != kNone) equal.push_back((uint64_t{a} << 32) | b);
  });
  equal_.reset();
  for (uint64_t key : equal) equal_.insert(key, 0);
  return true;
}

Idx Exprs::mk_app(Idx f, const std::vector<Idx>& args) {
  for (Idx a : args) f = app(f, a);
  return f;
}

Idx Exprs::mk_binding(ExprKind kind, const std::vector<Idx>& vars, Idx body) {
  const uint32_t n = static_cast<uint32_t>(vars.size());
  Idx r = abstract(body, n, vars.data());
  for (uint32_t i = n; i-- > 0;) {
    const Local l = local(vars[i]);  // a copy: binder() may grow the tables
    r = binder(kind, l.name, abstract(l.type, i, vars.data()), r, l.info);
  }
  return r;
}

uint32_t Exprs::struct_hash(Idx e) {
  if (const uint32_t h = slot(struct_hash_, e, uint32_t{0}); h != 0) return h;
  const ExprNode n = ex_.exprs[e];
  uint64_t h = mix(0, static_cast<uint64_t>(n.kind));
  switch (n.kind) {
    case ExprKind::BVar:
    case ExprKind::FVar: h = mix(h, n.a); break;
    case ExprKind::Sort: break;                            // levels compare by normal form
    case ExprKind::Const: h = mix(mix(h, n.a), n.c); break;  // the name, the number of levels
    case ExprKind::App: h = mix(mix(h, struct_hash(n.a)), struct_hash(n.b)); break;
    case ExprKind::Lam:
    case ExprKind::Pi: h = mix(mix(h, struct_hash(n.b)), struct_hash(n.c)); break;
    case ExprKind::Let: h = mix(mix(mix(h, struct_hash(n.b)), struct_hash(n.c)), struct_hash(n.d)); break;
    case ExprKind::Proj: h = mix(mix(mix(h, n.a), n.b), struct_hash(n.c)); break;
    case ExprKind::NatLit:
    case ExprKind::StrLit: h = mix(h, std::hash<std::string>{}(lit_value(e))); break;
    case ExprKind::MData: h = struct_hash(n.a); break;
  }
  const uint32_t r = static_cast<uint32_t>(h) | 1;  // never 0, which marks "not computed"
  return slot(struct_hash_, e, uint32_t{0}) = r;
}

bool Exprs::is_equal(Idx a, Idx b, const Levels& lv) {
  if (a == b) return true;
  if (struct_hash(a) != struct_hash(b)) return false;
  const uint64_t key = (uint64_t{a} << 32) | b;
  if (equal_.contains(key)) return true;
  const ExprNode m = ex_.exprs[a], n = ex_.exprs[b];
  if (m.kind != n.kind) return false;
  bool r = false;
  switch (m.kind) {
    case ExprKind::BVar:
    case ExprKind::FVar: r = m.a == n.a; break;  // the index, the local
    case ExprKind::Sort: r = lv.same(m.a, n.a); break;
    case ExprKind::Const: {
      const std::vector<Idx> ls = const_levels(a), ms = const_levels(b);
      r = m.a == n.a && ls.size() == ms.size();
      for (size_t i = 0; r && i < ls.size(); ++i) r = lv.same(ls[i], ms[i]);
      break;
    }
    case ExprKind::App: r = is_equal(m.a, n.a, lv) && is_equal(m.b, n.b, lv); break;
    case ExprKind::Lam:
    case ExprKind::Pi: r = is_equal(m.b, n.b, lv) && is_equal(m.c, n.c, lv); break;  // domain, body
    case ExprKind::Let:
      r = is_equal(m.b, n.b, lv) && is_equal(m.c, n.c, lv) && is_equal(m.d, n.d, lv);
      break;
    case ExprKind::Proj: r = m.a == n.a && m.b == n.b && is_equal(m.c, n.c, lv); break;
    case ExprKind::NatLit:
    case ExprKind::StrLit: r = lit_value(a) == lit_value(b); break;
    case ExprKind::MData: r = is_equal(m.a, n.a, lv); break;
  }
  if (r) equal_.insert(key, 0);
  return r;
}

}  // namespace cxxlean
