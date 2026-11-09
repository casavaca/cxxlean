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
  uint64_t h = mix(static_cast<uint64_t>(n.kind), static_cast<uint64_t>(n.bi));
  switch (n.kind) {
    case ExprKind::Const:
      h = mix(h, n.a);
      for (Idx i = 0; i < n.c; ++i) h = mix(h, ex_.level_lists[n.b + i]);
      return h;
    case ExprKind::NatLit: return mix(h, std::hash<std::string>{}(ex_.nat_lits[n.a]));
    default: return mix(mix(mix(mix(h, n.a), n.b), n.c), n.d);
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
  interned_.insert(h, i);
  return i;
}

Idx Exprs::bvar(uint32_t i) { return push({ExprKind::BVar, BinderInfo::Default, i}); }
Idx Exprs::fvar(Idx id) { return push({ExprKind::FVar, BinderInfo::Default, id}); }
Idx Exprs::nat_lit(const std::string& digits) {
  const size_t before = ex_.exprs.size();
  ex_.nat_lits.push_back(digits);
  const Idx r = push({ExprKind::NatLit, BinderInfo::Default, static_cast<Idx>(ex_.nat_lits.size() - 1)});
  if (ex_.exprs.size() == before) ex_.nat_lits.pop_back();  // an earlier node: its digits suffice
  return r;
}
Idx Exprs::sort(Idx level) { return push({ExprKind::Sort, BinderInfo::Default, level}); }
Idx Exprs::constant(Idx name, const std::vector<Idx>& levels) {
  const size_t before = ex_.exprs.size();
  const Idx first = static_cast<Idx>(ex_.level_lists.size());
  ex_.level_lists.insert(ex_.level_lists.end(), levels.begin(), levels.end());
  const Idx r = push({ExprKind::Const, BinderInfo::Default, name, first, static_cast<Idx>(levels.size())});
  if (ex_.exprs.size() == before) ex_.level_lists.resize(first);  // an earlier node has these levels
  return r;
}

Idx Exprs::app(Idx f, Idx arg) { return push({ExprKind::App, BinderInfo::Default, f, arg}); }

Idx Exprs::binder(ExprKind kind, Idx name, Idx type, Idx body, BinderInfo bi) {
  return push({kind, bi, name, type, body});
}

Idx Exprs::proj(Idx sname, uint32_t idx, Idx e) { return push({ExprKind::Proj, BinderInfo::Default, sname, idx, e}); }

Idx Exprs::let(Idx name, Idx type, Idx value, Idx body) {
  return push({ExprKind::Let, BinderInfo::Default, name, type, value, body});
}

Idx Exprs::push_local(Idx name, Idx type, Idx value) {
  locals_.push_back(Local{name, type, value});
  return fvar(static_cast<Idx>(locals_.size() - 1));
}

uint32_t Exprs::loose_bvar_range(Idx e) {
  if (uint32_t r = slot(loose_range_, e, UINT32_MAX); r != UINT32_MAX) return r;
  const ExprNode n = ex_.exprs[e];
  // Under a binder, bvar 0 is bound, so the body's range counts one less.
  auto under = [](uint32_t r) { return r > 0 ? r - 1 : 0; };
  uint32_t r = 0;
  switch (n.kind) {
    case ExprKind::BVar: r = n.a + 1; break;
    case ExprKind::App: r = std::max(loose_bvar_range(n.a), loose_bvar_range(n.b)); break;
    case ExprKind::Lam:
    case ExprKind::Pi: r = std::max(loose_bvar_range(n.b), under(loose_bvar_range(n.c))); break;
    case ExprKind::Let:
      r = std::max({loose_bvar_range(n.b), loose_bvar_range(n.c), under(loose_bvar_range(n.d))});
      break;
    case ExprKind::Proj: r = loose_bvar_range(n.c); break;
    case ExprKind::MData: r = loose_bvar_range(n.a); break;
    default: r = 0;  // Sort, Const, literals, FVar
  }
  return slot(loose_range_, e, UINT32_MAX) = r;
}

bool Exprs::has_fvar(Idx e) {
  if (uint8_t h = slot(has_fvar_, e, uint8_t{2}); h != 2) return h;
  const ExprNode n = ex_.exprs[e];
  bool h = false;
  switch (n.kind) {
    case ExprKind::FVar: h = true; break;
    case ExprKind::App: h = has_fvar(n.a) || has_fvar(n.b); break;
    case ExprKind::Lam:
    case ExprKind::Pi: h = has_fvar(n.b) || has_fvar(n.c); break;
    case ExprKind::Let: h = has_fvar(n.b) || has_fvar(n.c) || has_fvar(n.d); break;
    case ExprKind::Proj: h = has_fvar(n.c); break;
    case ExprKind::MData: h = has_fvar(n.a); break;
    default: h = false;
  }
  slot(has_fvar_, e, uint8_t{2}) = h;
  return h;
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

Idx Exprs::instantiate(Idx body, Idx value) {
  inst_value_ = value;
  inst_done_.reset();
  return instantiate_go(body, 0);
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
      // `bvar depth` is the variable being replaced. A larger index points
      // past it, at a binder that is now one closer.
      r = n.a == depth ? inst_value_ : bvar(n.a - 1);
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

Idx Exprs::abstract(Idx e, Idx fvar_node) {
  abs_id_ = ex_.exprs[fvar_node].a;
  abs_done_.reset();
  return abstract_go(e, 0);
}

Idx Exprs::abstract_go(Idx e, uint32_t depth) {
  if (!has_fvar(e)) return e;
  const uint64_t key = (uint64_t{e} << 32) | depth;
  if (const Idx* r = abs_done_.find(key)) return *r;
  ExprNode n = ex_.exprs[e];
  Idx r;
  switch (n.kind) {
    // Under `depth` binders, the new binder is `bvar depth`.
    case ExprKind::FVar: r = n.a == abs_id_ ? bvar(depth) : e; break;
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

void Exprs::truncate(const Mark& m) {
  ex_.exprs.resize(m.exprs);
  interned_.reset();
  ex_.level_lists.resize(m.level_lists);
  ex_.nat_lits.resize(m.nat_lits);
  locals_.resize(m.locals);
  if (loose_range_.size() > m.exprs) loose_range_.resize(m.exprs);
  if (has_fvar_.size() > m.exprs) has_fvar_.resize(m.exprs);
  if (struct_hash_.size() > m.exprs) struct_hash_.resize(m.exprs);
  equal_.clear();
}

Idx Exprs::mk_app(Idx f, const std::vector<Idx>& args) {
  for (Idx a : args) f = app(f, a);
  return f;
}

Idx Exprs::mk_binding(ExprKind kind, const std::vector<Idx>& vars, Idx body) {
  for (size_t i = vars.size(); i-- > 0;) {
    const Local l = local(vars[i]);  // a copy: binder() may grow the tables
    body = binder(kind, l.name, l.type, abstract(body, vars[i]), BinderInfo::Default);
  }
  return body;
}

uint64_t Exprs::struct_hash(Idx e) {
  if (const uint64_t h = slot(struct_hash_, e, uint64_t{0}); h != 0) return h;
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
  h |= 1;  // never 0, which marks "not computed"
  return slot(struct_hash_, e, uint64_t{0}) = h;
}

bool Exprs::is_equal(Idx a, Idx b, const Levels& lv) {
  if (a == b) return true;
  if (struct_hash(a) != struct_hash(b)) return false;
  const uint64_t key = (uint64_t{a} << 32) | b;
  if (equal_.count(key)) return true;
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
  if (r) equal_.insert(key);
  return r;
}

}  // namespace cxxlean
