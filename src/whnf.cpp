// Weak head normal form (whnf): compute a term at its head until no rule
// applies, and leave everything below the head alone.
//
// The checker needs this whenever it asks "is this type a Sort?" or "is this
// type a Pi?". A type can be one without looking like one: after
// `def T := Type`, the type `T` is a Const, but it computes to `Type`.
//
// The computation rules, each named as in the literature:
//
//   beta   (fun x => b) a   ⇒  b[x := a]
//   delta  c.{us}           ⇒  the value of c, with its universe parameters
//                              set to us (only for `def` and `theorem`)
//   zeta   let x := v; b    ⇒  b[x := v], and a let variable x ⇒ v
//   proj   (S.mk a b).1     ⇒  a     (`.1` is field 0 of the structure S)
//   iota   a recursor applied to a constructor ⇒ its rule for that
//          constructor (reduce_recursor); likewise Quot.lift and Quot.ind
//          applied to Quot.mk
//
// As in the official kernel, the work is split in two. `whnf_core` applies
// every rule except delta; `whnf` alternates it with one delta step until
// neither changes anything. Keeping delta apart matters later: definitional
// equality wants to unfold definitions one at a time, lazily.
//
// Literals (literal.cpp) count as constructors: a rule that needs one opens
// the literal by one layer, 5 to Nat.succ 4.
#include "typecheck.hpp"

namespace cxxlean {

Idx TypeChecker::whnf_core(Idx e, bool cheap_proj) {
  switch (x_.kind(e)) {
    case ExprKind::App:
    case ExprKind::Proj:
    case ExprKind::Let: break;  // below
    case ExprKind::MData: return whnf_core(x_.mdata_expr(e), cheap_proj);
    case ExprKind::FVar: {
      // zeta for a variable made by infer_let: it stands for its value.
      const Idx value = x_.local(e).value;
      return value == kNone ? e : whnf_core(value, cheap_proj);
    }
    default:
      // Sort, Pi, Lam, Const, BVar and literals are already in whnf as far
      // as whnf_core goes. A Const may still unfold: that is delta, in whnf.
      return e;
  }

  // A node always has the same whnf_core, as the official kernel's cache
  // says. A result found with cheap_proj is reduced less, so only the full
  // one is stored; either may be returned, as def eq accepts both.
  if (const Idx* r = caches_.find<CacheId::WhnfCore>(e)) return *r;
  Idx r = e;
  switch (x_.kind(e)) {
    case ExprKind::App: {
      // `f a b`: put the head f in whnf first; the lambda that a goes into
      // may only appear then.
      const Idx f0 = x_.get_app_fn(e);
      const Idx f = whnf_core(f0, cheap_proj);
      if (f == f0 && x_.kind(f) != ExprKind::Lam) {
        // The head does not move: a recursor may still compute. (Not
        // stored, as in the official kernel.)
        const Idx red = reduce_recursor(e);
        return red == kNone ? e : whnf_core(red, cheap_proj);
      }
      const AppArgs args = x_.get_app_args(e);
      if (x_.kind(f) == ExprKind::Lam) {
        // beta, as many arguments as there are lambdas, all in one
        // instantiate. Each argument is closed, as `instantiate` requires.
        Idx b = f;
        uint32_t m = 0;
        while (m < args.size() && x_.kind(b) == ExprKind::Lam) b = x_.binding_body(b), ++m;
        b = x_.instantiate_rev(b, m, args.data());
        for (size_t i = m; i < args.size(); ++i) b = x_.app(b, args[i]);
        r = whnf_core(b, cheap_proj);
      } else {
        Idx b = f;
        for (Idx a : args) b = x_.app(b, a);
        r = whnf_core(b, cheap_proj);
      }
      break;
    }
    case ExprKind::Proj:
      if (const Idx p = reduce_proj(e, cheap_proj); p != kNone) r = whnf_core(p, cheap_proj);
      break;
    case ExprKind::Let:  // zeta. The value is closed, as `instantiate` requires.
      r = whnf_core(x_.instantiate(x_.let_body(e), x_.let_value(e)), cheap_proj);
      break;
    default: break;
  }
  if (!cheap_proj) caches_.insert<CacheId::WhnfCore>(e, r);
  return r;
}

// proj. Computes the structure under `p.i` until it shows its constructor,
// and returns field i; kNone when it does not get there.
Idx TypeChecker::reduce_proj(Idx e, bool cheap_proj) {
  const Idx p = x_.proj_expr(e);
  const Idx c = cheap_proj ? whnf_core(p, cheap_proj) : whnf(p);
  return reduce_proj_core(c, x_.proj_sname(e), x_.proj_idx(e));
}

// Field idx of `c`, when c is `S.mk params fields` for the structure `sname`.
Idx TypeChecker::reduce_proj_core(Idx c, NameIdx sname, uint32_t idx) {
  if (x_.kind(c) == ExprKind::StrLit) c = whnf(string_lit_to_constructor(c));
  const Idx mk = x_.get_app_fn(c);
  if (x_.kind(mk) != ExprKind::Const) return kNone;
  const Decl* ctor = find_decl(x_.const_name(mk));
  // A constructor of another type can only come from an ill-typed term,
  // which infer_proj rejects; do not project it.
  if (!ctor || ctor->kind != DeclKind::Ctor || ctor->induct != sname) return kNone;
  const AppArgs args = x_.get_app_args(c);
  return ctor->num_params + idx < args.size() ? args[ctor->num_params + idx] : kNone;
}

// The declaration of the constant at the head of `e` (`c` in `c a b`), if
// delta can unfold it; nullptr otherwise.
const Decl* TypeChecker::is_delta(Idx e) const {
  const Idx f = x_.get_app_fn(e);
  if (x_.kind(f) != ExprKind::Const) return nullptr;
  const Decl* found = find_decl(x_.const_name(f));
  if (!found) return nullptr;
  const Decl& d = *found;
  // Axioms, inductive types, constructors and recursors have no value to
  // unfold. `opaque` has one, but promises never to unfold it.
  if (d.kind != DeclKind::Def && d.kind != DeclKind::Thm) return nullptr;
  if (d.lparams.size() != x_.const_num_levels(f)) return nullptr;  // infer rejects this case
  return &d;
}

// delta. Unfolds the constant at the head of `e`, keeping its arguments:
// `c a b` becomes `v a b`, where `v` is the value of `c`. Returns kNone when
// is_delta says no.
Idx TypeChecker::unfold_definition(Idx e) {
  if (x_.kind(e) == ExprKind::App) {
    const Idx f = unfold_definition(x_.app_fn(e));
    return f == kNone ? kNone : x_.app(f, x_.app_arg(e));
  }
  const Decl* d = is_delta(e);
  if (!d) return kNone;
  record_unfold(d->name);
  return instantiate_value_lparams(*d, e);
}

// The value of `c.{us}`, the official instantiate_value_lparams.
Idx TypeChecker::instantiate_value_lparams(const Decl& d, Idx c) { return lparams_of(value_of(d), d, c, 0); }

// `e`, a term of declaration d, with d's universe parameters set to the
// levels of the Const node `c`: its value (which = 0) or the right side of
// its rule i (which = i + 1). A program that computes unfolds the same
// constant at the same levels again and again, and each time the result is
// the same term: so it is made once per Const node, and remembered.
Idx TypeChecker::lparams_of(Idx e, const Decl& d, Idx c, uint32_t which) {
  if (d.lparams.empty()) return e;
  if (const Idx* r = caches_.find<CacheId::LParams>(c, which)) return *r;
  const Idx v = x_.instantiate_lparams(e, d.lparams, x_.const_levels(c), lv_);
  caches_.insert<CacheId::LParams>(c, which, v);
  return v;
}

// A recursor that computes: Quot.lift and Quot.ind on Quot.mk (quot.cpp),
// or iota. kNone when `e` is neither.
Idx TypeChecker::reduce_recursor(Idx e) {
  Idx r = quot_reduce_rec(e);
  if (r == kNone) r = inductive_reduce_rec(e);
  if (r != kNone) record_unfold(x_.const_name(x_.get_app_fn(e)));
  return r;
}

// iota, the official inductive_reduce_rec (inductive.h). For
//
//   Nat.rec M z s (succ k) x
//           ^^^^^ ^^^^^^^^ ^
//           params, motives, minors (and indices) · major · extra
//
// put the major premise in whnf; if it is a constructor, take the
// recursor's rule for it and apply it to the params, motives and minors,
// then the constructor's fields, then the extra arguments:
//
//   (fun motive z s n => s n (Nat.rec motive z s n)) M z s k x
//
// whnf_core does the beta. The indices are not passed: the constructor
// fixes them. Before giving up on a major premise that is not a
// constructor, two rules may still turn it into one: K, and structure eta.
// kNone when `e` is not a recursor that computes.
Idx TypeChecker::inductive_reduce_rec(Idx e) {
  const Idx fn = x_.get_app_fn(e);
  if (x_.kind(fn) != ExprKind::Const) return kNone;
  const Decl* rec = find_decl(x_.const_name(fn));
  if (!rec || rec->kind != DeclKind::Rec) return kNone;
  const AppArgs args = x_.get_app_args(e);
  const size_t nstart = rec->num_params + rec->num_motives + rec->num_minors;
  const size_t major_idx = nstart + rec->num_indices;
  if (major_idx >= args.size()) return kNone;  // no major premise yet

  const NameIdx induct = major_induct(*rec);
  Idx major = args[major_idx];
  if (rec->k) major = to_cnstr_when_K(*rec, induct, major);
  // A structure's value is its constructor applied to its fields (eta), so
  // there is no need to compute it first; and computing it may never end,
  // as a proof need not have a whnf. Other values are computed.
  if (const Idx eta = to_cnstr_when_structure(*rec, induct, major); eta != major) {
    major = eta;
  } else {
    major = whnf(major);
    if (x_.kind(major) == ExprKind::NatLit)
      major = nat_lit_to_constructor(major);  // 5 is succ 4
    else if (x_.kind(major) == ExprKind::StrLit)
      major = whnf(string_lit_to_constructor(major));
  }

  // The rule for the major premise's constructor.
  const Idx c = x_.get_app_fn(major);
  if (x_.kind(c) != ExprKind::Const) return kNone;  // stuck: a variable, …
  const RecRule* rule = nullptr;
  uint32_t rule_idx = 0;
  for (uint32_t i = 0; i < rec->rules.size(); ++i)
    if (rec->rules[i].ctor == x_.const_name(c)) rule = &rec->rules[i], rule_idx = i;
  if (!rule) return kNone;
  const AppArgs fields = x_.get_app_args(major);
  if (rule->nfields > fields.size()) return kNone;  // a constructor not fully applied
  if (x_.const_num_levels(fn) != rec->lparams.size()) return kNone;  // infer rejects this

  Idx r = lparams_of(rhs_of(*rec, *rule), *rec, fn, rule_idx + 1);
  for (size_t i = 0; i < nstart; ++i) r = x_.app(r, args[i]);
  for (size_t i = fields.size() - rule->nfields; i < fields.size(); ++i) r = x_.app(r, fields[i]);
  for (size_t i = major_idx + 1; i < args.size(); ++i) r = x_.app(r, args[i]);
  return r;
}

// The inductive type of a recursor's major premise, read off its type (the
// official get_major_induct): I for I.rec, but List for Tree.rec_1 of a
// nested Tree. kNone if the type is not as expected.
NameIdx TypeChecker::major_induct(const Decl& rec) {
  if (auto it = major_induct_.find(rec.name); it != major_induct_.end()) return it->second;
  Idx t = type_of(rec);
  const size_t major_idx = rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices;
  for (size_t i = 0; i < major_idx && x_.kind(t) == ExprKind::Pi; ++i) t = x_.binding_body(t);
  NameIdx r = NameIdx::None;
  if (x_.kind(t) == ExprKind::Pi) {
    const Idx fn = x_.get_app_fn(x_.binding_domain(t));
    if (x_.kind(fn) == ExprKind::Const) r = x_.const_name(fn);
  }
  return major_induct_[rec.name] = r;
}

// K (inductive.cpp, section 8). For a K target such as Eq, a major premise
// `h : a = a` can only be `Eq.refl a`: return that, when its type matches
// h's. The constructor is the type's only one, at the type's universe
// levels and parameters; it has no fields. Otherwise `e` as it is.
Idx TypeChecker::to_cnstr_when_K(const Decl& rec, NameIdx induct, Idx e) {
  const Idx type = whnf(infer(e));
  const Idx I = x_.get_app_fn(type);
  if (x_.kind(I) != ExprKind::Const || x_.const_name(I) != induct) return e;
  const Decl* ind = find_decl(induct);
  const AppArgs targs = x_.get_app_args(type);
  if (!ind || ind->ctors.empty() || targs.size() < rec.num_params) return e;
  Idx c = x_.constant(ind->ctors[0], x_.const_levels(I));
  for (uint32_t i = 0; i < rec.num_params; ++i) c = x_.app(c, targs[i]);
  // `Eq.refl a : a = a`; h : a = b only when b ≡ a.
  if (!is_def_eq(type, infer(c))) return e;
  return c;
}

// Structure eta for iota. A major premise `p` of a structure type, such as
// p : α × β, is `Prod.mk p.1 p.2`: return that, so the recursor can take
// it apart. Also for a proposition whose recursor eliminates into any Sort
// (large elimination, inductive.cpp, section 7), such as And: its fields
// are proofs, and `And.rec (fun _ _ => 1) h` is a number, which only eta
// can compute when h is a variable. A proposition that eliminates only into
// Prop gets nothing from it, so it is left alone, as the official kernel
// does. Such a recursor has no universe parameter of its own; the block's
// first type tells how many the types have (the type of a nested
// recursor's major premise, List for Tree.rec_1, may have as many).
Idx TypeChecker::to_cnstr_when_structure(const Decl& rec, NameIdx induct, Idx e) {
  const Decl* ind = find_decl(induct);
  if (!ind || !is_non_rec_structure(*ind) || rec.block >= ex_.blocks.size()) return e;
  const Decl& first = ex_.decl(ex_.blocks[rec.block].types[0]);
  if (rec.lparams.size() == first.lparams.size()) return e;  // only into Prop
  const Idx head = x_.get_app_fn(e);
  if (x_.kind(head) == ExprKind::Const) {
    const Decl* d = find_decl(x_.const_name(head));
    if (d && d->kind == DeclKind::Ctor) return e;  // already a constructor
  }
  const Idx type = whnf(infer(e));
  const Idx I = x_.get_app_fn(type);
  if (x_.kind(I) != ExprKind::Const || x_.const_name(I) != induct) return e;
  // expand_eta_struct: S.mk params e.1 … e.n
  const Decl* mk = find_decl(ind->ctors[0]);
  const AppArgs targs = x_.get_app_args(type);
  if (!mk || targs.size() < mk->num_params) return e;
  Idx c = x_.constant(mk->name, x_.const_levels(I));
  for (uint32_t i = 0; i < mk->num_params; ++i) c = x_.app(c, targs[i]);
  for (uint32_t i = 0; i < mk->num_fields; ++i) c = x_.app(c, x_.proj(induct, i, e));
  return c;
}

Idx TypeChecker::whnf(Idx e) {
  switch (x_.kind(e)) {
    case ExprKind::Sort:
    case ExprKind::Pi:
    case ExprKind::Lam:
    case ExprKind::BVar:
    case ExprKind::NatLit:
    case ExprKind::StrLit: return e;  // nothing to do, and not worth a cache entry
    default: break;
  }
  if (const Idx* r = caches_.find<CacheId::Whnf>(e)) return *r;

  Idx t = e;
  Region region = open_region();
  while (true) {
    collect(region, {&t});  // collect.cpp
    t = whnf_core(t);
    if (const Idx v = reduce_nat(t); v != kNone) {  // Nat.succ 4 is 5
      t = v;
      break;
    }
    const Idx next = unfold_definition(t);
    if (next == kNone) break;
    t = next;
  }

  caches_.insert<CacheId::Whnf>(e, t);
  return t;
}

}  // namespace cxxlean
