#include "expr.hpp"

#include <algorithm>
#include <functional>
#include <stdexcept>
#include <unordered_map>

namespace cxxlean {

// A Nat literal's hash: its limbs, as GMP keeps them. Equal numbers have
// equal limbs, so equal literals hash alike.
static uint64_t nat_hash(const mpz_class& v) {
  const mp_limb_t* limbs = mpz_limbs_read(v.get_mpz_t());
  const size_t n = mpz_size(v.get_mpz_t());
  uint64_t h = mix(0, n);
  for (size_t i = 0; i < n; ++i) h = mix(h, limbs[i]);
  return h;
}

// Hash-consing (intern.hpp): a node with the content of one made earlier in
// this declaration is that node. The fields a node keeps in Export::extra,
// and a NatLit's value, count by what they hold, not by where.
uint64_t Exprs::node_hash(const ExprNode& n) const {
  const uint64_t tag = static_cast<uint64_t>(n.kind) | static_cast<uint64_t>(n.bi) << 8;
  const auto& x = ex_.extra;
  switch (n.kind) {
    case ExprKind::Const: {
      uint64_t h = mix(tag, n.a);
      for (Idx i = 0; i <= x[n.b]; ++i) h = mix(h, x[n.b + i]);  // the count, then the levels
      return h;
    }
    case ExprKind::Let:
    case ExprKind::Proj: return hash3(n.a, (uint64_t{x[n.b]} << 32) | x[n.b + 1], tag);
    case ExprKind::NatLit: return mix(tag, nat_hash(ex_.nat_lits[n.a]));
    default:  // most nodes, App above all: both fields in one go
      return hash3((uint64_t{n.a} << 32) | n.b, 0, tag);
  }
}

bool Exprs::same_node(const ExprNode& n, Idx other) const {
  const ExprNode& m = ex_.exprs[other];
  if (m.kind != n.kind || m.bi != n.bi) return false;
  const auto& x = ex_.extra;
  switch (n.kind) {
    case ExprKind::Const:
      if (m.a != n.a) return false;
      for (Idx i = 0; i <= x[n.b]; ++i)
        if (x[m.b + i] != x[n.b + i]) return false;
      return true;
    case ExprKind::Let:
    case ExprKind::Proj: return m.a == n.a && x[m.b] == x[n.b] && x[m.b + 1] == x[n.b + 1];
    case ExprKind::NatLit: return ex_.nat_lits[m.a] == ex_.nat_lits[n.a];
    default: return m.a == n.a && m.b == n.b;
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
Idx Exprs::nat_lit(const mpz_class& v) {
  const size_t before = ex_.exprs.size();
  ex_.nat_lits.push_back(v);
  const Idx r = push({.kind = ExprKind::NatLit, .a = static_cast<Idx>(ex_.nat_lits.size() - 1)});
  if (ex_.exprs.size() == before) ex_.nat_lits.pop_back();  // an earlier node: its value suffices
  return r;
}
Idx Exprs::sort(Idx level) { return push({.kind = ExprKind::Sort, .a = level}); }
Idx Exprs::push_with_extra(ExprNode n, std::initializer_list<Idx> fields) {
  const size_t before = ex_.exprs.size();
  n.b = static_cast<Idx>(ex_.extra.size());
  ex_.extra.insert(ex_.extra.end(), fields);
  const Idx r = push(n);
  if (ex_.exprs.size() == before) ex_.extra.resize(n.b);  // an earlier node has these fields
  return r;
}

Idx Exprs::constant(NameIdx name, const std::vector<Idx>& levels) {
  const size_t before = ex_.exprs.size();
  const Idx first = static_cast<Idx>(ex_.extra.size());
  ex_.extra.push_back(static_cast<Idx>(levels.size()));
  ex_.extra.insert(ex_.extra.end(), levels.begin(), levels.end());
  const Idx r = push({.kind = ExprKind::Const, .a = std::to_underlying(name), .b = first});
  if (ex_.exprs.size() == before) ex_.extra.resize(first);  // an earlier node has these levels
  return r;
}

Idx Exprs::app(Idx f, Idx arg) { return push({.kind = ExprKind::App, .a = f, .b = arg}); }

Idx Exprs::binder(ExprKind kind, Idx type, Idx body, BinderInfo bi) {
  return push({.kind = kind, .bi = bi, .a = type, .b = body});
}

Idx Exprs::proj(NameIdx sname, uint32_t idx, Idx e) {
  return push_with_extra({.kind = ExprKind::Proj, .a = e}, {std::to_underlying(sname), idx});
}

Idx Exprs::let(Idx type, Idx value, Idx body) {
  return push_with_extra({.kind = ExprKind::Let, .a = type}, {value, body});
}

Idx Exprs::push_local(Idx type, Idx value, BinderInfo info) {
  locals_.push_back(Local{type, value, info});
  return fvar(static_cast<Idx>(locals_.size() - 1));
}

// Both rewrites below walk the term once, keeping track of `depth`, the
// number of binders between the root and the current node. They remember
// what they did for each (node, depth), because terms share subterms: a
// proof can mention the same subterm a million times, and walking it a
// million times would be hopeless.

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
      const Idx t = instantiate_go(n.a, depth);
      r = binder(n.kind, t, instantiate_go(n.b, depth + 1), n.bi);
      break;
    }
    case ExprKind::Let: {
      const Idx t = instantiate_go(let_type(e), depth), v = instantiate_go(let_value(e), depth);
      r = let(t, v, instantiate_go(let_body(e), depth + 1));
      break;
    }
    case ExprKind::Proj: r = proj(proj_sname(e), proj_idx(e), instantiate_go(n.a, depth)); break;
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
      const Idx t = abstract_go(n.a, depth);
      r = binder(n.kind, t, abstract_go(n.b, depth + 1), n.bi);
      break;
    }
    case ExprKind::Let: {
      const Idx t = abstract_go(let_type(e), depth), v = abstract_go(let_value(e), depth);
      r = let(t, v, abstract_go(let_body(e), depth + 1));
      break;
    }
    case ExprKind::Proj: r = proj(proj_sname(e), proj_idx(e), abstract_go(n.a, depth)); break;
    case ExprKind::MData: r = abstract_go(n.a, depth); break;
    default: r = e;
  }
  abs_done_.insert(key, r);
  return r;
}

Idx Exprs::instantiate_lparams(Idx e, const std::vector<NameIdx>& ps, const std::vector<Idx>& us,
                               Levels& lv) {
  if (ps.empty()) return e;
  // Universe parameters are not bound by binders, so there is no depth here,
  // and a node maps to the same result wherever it occurs.
  lp_ps_ = &ps;
  lp_us_ = &us;
  lp_lv_ = &lv;
  lp_done_.reset();
  const Idx r = instantiate_lparams_go(e);
  if constexpr (kPoison) {
    // The test build checks the shortcut: walking every node, has_param
    // or not, gives the same term. The guard turns the shortcut back on
    // however the walk ends, a TooManyTerms included.
    struct SkipAgain {
      bool& skip;
      ~SkipAgain() { skip = true; }
    } guard{lp_skip_};
    lp_skip_ = false;
    lp_done_.reset();
    const Idx all = instantiate_lparams_go(e);
    if (all != r) poison_failed("instantiate_lparams: has_param skipped a universe parameter");
  }
  return r;
}

Idx Exprs::instantiate_lparams_go(Idx e) {
  if ((!kPoison || lp_skip_) && !has_param(e)) return e;  // no parameter inside: nothing to set
  if (const Idx* r = lp_done_.find(e)) return *r;
  ExprNode n = ex_.exprs[e];
  const std::vector<NameIdx>& ps = *lp_ps_;
  const std::vector<Idx>& us = *lp_us_;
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
      if (changed) r = constant(const_name(e), levels);
      break;
    }
    case ExprKind::App: {
      Idx f = instantiate_lparams_go(n.a), a = instantiate_lparams_go(n.b);
      if (f != n.a || a != n.b) r = app(f, a);
      break;
    }
    case ExprKind::Lam:
    case ExprKind::Pi: {
      Idx t = instantiate_lparams_go(n.a), b = instantiate_lparams_go(n.b);
      if (t != n.a || b != n.b) r = binder(n.kind, t, b, n.bi);
      break;
    }
    case ExprKind::Let: {
      const Idx t0 = let_type(e), v0 = let_value(e), b0 = let_body(e);
      Idx t = instantiate_lparams_go(t0), v = instantiate_lparams_go(v0), b = instantiate_lparams_go(b0);
      if (t != t0 || v != v0 || b != b0) r = let(t, v, b);
      break;
    }
    case ExprKind::Proj:
      if (Idx s = instantiate_lparams_go(n.a); s != n.a) r = proj(proj_sname(e), proj_idx(e), s);
      break;
    case ExprKind::MData: r = instantiate_lparams_go(n.a); break;
    default: break;  // BVar, FVar, literals: no levels inside
  }
  lp_done_.insert(e, r);
  return r;
}

// What the tables beside the nodes hold past the mark: the fields in
// Export::extra, the digits of NatLits, the locals, the wide ranges and the
// structural hashes. truncate and compact both drop the nodes past a mark,
// and then this, so a new side table is added here, once.
void Exprs::drop_side_tables(const Mark& m) {
  ex_.extra.resize(m.extra);
  ex_.nat_lits.resize(m.nat_lits);
  locals_.resize(m.locals);
  for (auto it = ex_.wide_ranges.begin(); it != ex_.wide_ranges.end();)
    it = it->first >= m.exprs ? ex_.wide_ranges.erase(it) : std::next(it);
  if (struct_hash_.size() > m.exprs) struct_hash_.resize(m.exprs);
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
  drop_side_tables(m);
  equal_.reset();
}

// The children of a node: the fields that are nodes themselves.
int Exprs::children(const ExprNode& n, Idx out[3]) const {
  switch (n.kind) {
    case ExprKind::App:
    case ExprKind::Lam:
    case ExprKind::Pi: out[0] = n.a, out[1] = n.b; return 2;
    case ExprKind::Let: out[0] = n.a, out[1] = ex_.extra[n.b], out[2] = ex_.extra[n.b + 1]; return 3;
    case ExprKind::Proj:
    case ExprKind::MData: out[0] = n.a; return 1;
    default: return 0;
  }
}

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
  moved.ref_.clear();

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

  // 2. Copy the kept nodes out, with what their side tables hold, every
  // child at its new place. n.b of a node with fields in Export::extra
  // points into kept_extra meanwhile.
  // Until the nodes are in place there is nothing to check moved against
  // (the test build's reference): this is moved, unchecked.
  auto to = [&](Idx e) { return moved.find(e); };
  std::vector<ExprNode> kept;
  std::vector<Idx> kept_from;  // the test build: where each kept node was
  std::vector<Idx> kept_extra;
  std::vector<mpz_class> kept_lits;
  kept.reserve(count);
  const auto& x = ex_.extra;
  for (Idx e = base; e < end; ++e) {
    if (to(e) == kNone) continue;
    ExprNode n = ex_.exprs[e];
    const Idx at = static_cast<Idx>(kept_extra.size());
    switch (n.kind) {
      case ExprKind::Const:
        kept_extra.insert(kept_extra.end(), x.begin() + n.b, x.begin() + n.b + 1 + x[n.b]);
        n.b = at;
        break;
      case ExprKind::Let:
        kept_extra.push_back(to(x[n.b]));
        kept_extra.push_back(to(x[n.b + 1]));
        n.a = to(n.a);
        n.b = at;
        break;
      case ExprKind::Proj:
        kept_extra.push_back(x[n.b]);
        kept_extra.push_back(x[n.b + 1]);
        n.a = to(n.a);
        n.b = at;
        break;
      case ExprKind::NatLit:
        kept_lits.push_back(ex_.nat_lits[n.a]);
        n.a = static_cast<Idx>(kept_lits.size() - 1);
        break;
      case ExprKind::App:
      case ExprKind::Lam:
      case ExprKind::Pi: n.a = to(n.a), n.b = to(n.b); break;
      case ExprKind::MData: n.a = to(n.a); break;
      default: break;
    }
    kept.push_back(n);
    if constexpr (kPoison) kept_from.push_back(e);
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
  drop_side_tables(m);

  // 4. Put the kept nodes back, in the same order: node i lands at to_ + i.
  for (size_t k = 0; k < kept.size(); ++k) {
    ExprNode n = kept[k];
    size_t len = 0;  // how many fields n keeps in Export::extra
    if (n.kind == ExprKind::Const) len = 1 + kept_extra[n.b];
    if (n.kind == ExprKind::Let || n.kind == ExprKind::Proj) len = 2;
    if (len > 0) {
      const Idx first = static_cast<Idx>(ex_.extra.size());
      ex_.extra.insert(ex_.extra.end(), kept_extra.begin() + n.b, kept_extra.begin() + n.b + len);
      n.b = first;
    } else if (n.kind == ExprKind::NatLit) {
      ex_.nat_lits.push_back(std::move(kept_lits[n.a]));
      n.a = static_cast<Idx>(ex_.nat_lits.size() - 1);
    }
    const Idx at = push(n);
    if (at != ex_.exprs.size() - 1) throw std::logic_error("compact: a kept node was already there");
    if constexpr (kPoison) {
      if (moved.find(kept_from[k]) != at) poison_failed("compact put a node somewhere else than Relocation says");
      moved.ref_[kept_from[k]] = at;
    }
  }

  // 5. What points at nodes: the roots, and is_equal's memo.
  for (Idx* r : roots) *r = moved(*r);
  std::vector<uint64_t> equal;
  equal_.for_each([&](uint64_t key, Idx) {
    const auto [t, s] = pair_nodes(key);
    const Idx a = moved(t), b = moved(s);
    if (a != kNone && b != kNone) equal.push_back(pair_key(a, b));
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
    const Local l = local(vars[i]);
    r = binder(kind, abstract(l.type, i, vars.data()), r, l.info);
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
    case ExprKind::Const: h = mix(mix(h, n.a), const_num_levels(e)); break;  // the name, the number of levels
    case ExprKind::App: h = mix(mix(h, struct_hash(n.a)), struct_hash(n.b)); break;
    case ExprKind::Lam:
    case ExprKind::Pi: h = mix(mix(h, struct_hash(n.a)), struct_hash(n.b)); break;  // domain, body
    case ExprKind::Let:
      h = mix(mix(mix(h, struct_hash(let_type(e))), struct_hash(let_value(e))), struct_hash(let_body(e)));
      break;
    case ExprKind::Proj: h = mix(mix(mix(h, std::to_underlying(proj_sname(e))), proj_idx(e)), struct_hash(proj_expr(e))); break;
    case ExprKind::NatLit: h = mix(h, nat_hash(ex_.nat_lits[n.a])); break;
    case ExprKind::StrLit: h = mix(h, std::hash<std::string>{}(ex_.strings[n.a])); break;
    case ExprKind::MData: h = struct_hash(n.a); break;
  }
  const uint32_t r = static_cast<uint32_t>(h) | 1;  // never 0, which marks "not computed"
  return slot(struct_hash_, e, uint32_t{0}) = r;
}

bool Exprs::is_equal(Idx a, Idx b, const Levels& lv) {
  if (a == b) return true;
  if (struct_hash(a) != struct_hash(b)) return false;
  const uint64_t key = pair_key(a, b);  // equal is symmetric: one key for both orders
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
    case ExprKind::Pi: r = is_equal(m.a, n.a, lv) && is_equal(m.b, n.b, lv); break;  // domain, body
    case ExprKind::Let:
      r = is_equal(let_type(a), let_type(b), lv) && is_equal(let_value(a), let_value(b), lv) &&
          is_equal(let_body(a), let_body(b), lv);
      break;
    case ExprKind::Proj:
      r = proj_sname(a) == proj_sname(b) && proj_idx(a) == proj_idx(b) && is_equal(proj_expr(a), proj_expr(b), lv);
      break;
    case ExprKind::NatLit: r = ex_.nat_lits[m.a] == ex_.nat_lits[n.a]; break;
    case ExprKind::StrLit: r = ex_.strings[m.a] == ex_.strings[n.a]; break;
    case ExprKind::MData: r = is_equal(m.a, n.a, lv); break;
  }
  if (r) equal_.insert(key, 0);
  return r;
}

}  // namespace cxxlean
