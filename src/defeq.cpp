// Definitional equality: `t ≡ s` when the two terms compute to the same
// thing. This is the equality the kernel uses when it compares types: `f a`
// type-checks when the type of `a` is definitionally equal to the domain of f.
//
// The rules (each one is a reason to say "equal"):
//
//   * the same term;
//   * Sort u ≡ Sort v          when u and v are equivalent levels;
//   * binders                  `(x : A) → B ≡ (x : A') → B'` when A ≡ A' and,
//                              with a fresh x : A', B ≡ B' (the same for fun);
//   * computation              t ≡ s when t computes to t' and t' ≡ s (beta,
//                              delta, ...: the rules of whnf.cpp);
//   * congruence               f a ≡ g b when f ≡ g and a ≡ b;
//   * proof irrelevance        p ≡ q when both are proofs of the same
//                              proposition: a proof carries no data, so any
//                              two proofs of P may stand for each other;
//   * eta                      fun x => f x ≡ f: a function is determined by
//                              what it does to an argument;
//   * unit eta                 a ≡ b when their type is a structure with no
//                              fields, such as Unit: it has one element;
//   * structure eta            ⟨p.1, p.2⟩ ≡ p: a structure is determined by
//                              its fields.
//
// Literals are constructors written compactly (literal.cpp): 5 ≡ succ x
// when 4 ≡ x, and "abc" ≡ String.ofList … by expanding the literal.
//
// The order of the work follows the official kernel's is_def_eq_core:
// cheap tests first, then whnf_core on both sides (no delta), then unfold
// definitions one at a time ("lazy delta"), and only then compare the stuck
// terms piece by piece. The reason for laziness: `f a ≡ f b` is often true
// because a ≡ b, and that is much cheaper to find than unfolding f.
#include "typecheck.hpp"

namespace cxxlean {

namespace {

// The official compare(reducibility_hints): which side to unfold first.
// Negative: unfold t. Positive: unfold s. Zero: unfold both.
//
// Every definition has a height: one more than the highest definition its
// value mentions. Unfolding the higher one first moves both sides towards
// the same definitions, where the arguments can be compared. An `abbrev` is
// unfolded before anything else; a theorem counts as opaque here, so it is
// unfolded last.
int compare_hints(const Decl& t, const Decl& s) {
  if (t.hint == s.hint) {
    if (t.hint != HintKind::Regular || t.height == s.height) return 0;
    return t.height > s.height ? -1 : 1;
  }
  if (t.hint == HintKind::Opaque) return 1;
  if (s.hint == HintKind::Opaque) return -1;
  return t.hint == HintKind::Abbrev ? -1 : 1;
}


}  // namespace

bool TypeChecker::is_def_eq(Idx t, Idx s) {
  if (caches_.contains<CacheId::EqvSuccess>(t, s)) return true;
  const bool r = is_def_eq_core(t, s);
  if (r) caches_.add<CacheId::EqvSuccess>(t, s);
  return r;
}

// The cases that need no computation. Undef: this test cannot tell.
TypeChecker::LBool TypeChecker::quick_is_def_eq(Idx t, Idx s) {
  // The same term, as the official kernel's structural `t == s`: hash-consing
  // makes equal terms one node only among the terms made in this
  // declaration, so a term made here and one from the export are compared
  // node by node (struct_hash rejects most unequal pairs at once).
  if (t == s || x_.is_equal(t, s, lv_)) return LBool::True;
  const ExprKind k = x_.kind(t);
  if (k != x_.kind(s)) return LBool::Undef;
  auto lbool = [](bool b) { return b ? LBool::True : LBool::False; };
  switch (k) {
    case ExprKind::Lam:
    case ExprKind::Pi: return lbool(is_def_eq_binding(t, s));
    case ExprKind::Sort: return lbool(lv_.is_equivalent(x_.sort_level(t), x_.sort_level(s)));
    case ExprKind::MData: return lbool(is_def_eq(x_.mdata_expr(t), x_.mdata_expr(s)));
    case ExprKind::NatLit: return lbool(x_.nat_digits(t) == x_.nat_digits(s));
    case ExprKind::StrLit: return lbool(x_.str_value(t) == x_.str_value(s));
    case ExprKind::Const:
      if (x_.const_name(t) == x_.const_name(s) && is_def_eq_levels(t, s)) return LBool::True;
      return LBool::Undef;
    case ExprKind::FVar: return x_.fvar_id(t) == x_.fvar_id(s) ? LBool::True : LBool::Undef;
    default: return LBool::Undef;
  }
}

// `(x : A) → B ≡ (x : A') → B'`: A ≡ A', then B ≡ B' with a fresh x : A' put
// in for the bound variable on both sides. Lambdas the same way. As in the
// official kernel, a run of binders is opened at once: each pair of
// domains is compared with the variables before it put in, and the bodies
// are opened only at the end. A body that does not use its variable gets
// no variable (any term would do; the official kernel puts in Prop).
bool TypeChecker::is_def_eq_binding(Idx t, Idx s) {
  const ExprKind k = x_.kind(t);
  std::vector<Idx> xs;
  do {
    const Exprs::Binder bt = x_.binder_of(t), bs = x_.binder_of(s);
    const uint32_t n = static_cast<uint32_t>(xs.size());
    Idx s_domain = kNone;
    if (bt.domain != bs.domain) {
      s_domain = x_.instantiate_rev(bs.domain, n, xs.data());
      if (!is_def_eq(x_.instantiate_rev(bt.domain, n, xs.data()), s_domain)) return false;
    }
    if (x_.loose_bvar_range(bt.body) > 0 || x_.loose_bvar_range(bs.body) > 0) {
      if (s_domain == kNone) s_domain = x_.instantiate_rev(bs.domain, n, xs.data());
      xs.push_back(x_.push_local(s_domain, kNone, bs.info));
    } else {
      xs.push_back(x_.sort(Levels::zero()));  // not used
    }
    t = bt.body;
    s = bs.body;
  } while (x_.kind(t) == k && x_.kind(s) == k);
  const uint32_t n = static_cast<uint32_t>(xs.size());
  return is_def_eq(x_.instantiate_rev(t, n, xs.data()), x_.instantiate_rev(s, n, xs.data()));
}

// The universe arguments of two constants, pairwise equivalent.
bool TypeChecker::is_def_eq_levels(Idx t_fn, Idx s_fn) {
  const std::vector<Idx> us = x_.const_levels(t_fn), vs = x_.const_levels(s_fn);
  if (us.size() != vs.size()) return false;
  for (size_t i = 0; i < us.size(); ++i)
    if (!lv_.is_equivalent(us[i], vs[i])) return false;
  return true;
}

// The arguments of two applications pairwise equal, ignoring the functions.
bool TypeChecker::is_def_eq_args(Idx t, Idx s) {
  while (x_.kind(t) == ExprKind::App && x_.kind(s) == ExprKind::App) {
    if (!is_def_eq(x_.app_arg(t), x_.app_arg(s))) return false;
    t = x_.app_fn(t);
    s = x_.app_fn(s);
  }
  return x_.kind(t) != ExprKind::App && x_.kind(s) != ExprKind::App;
}

// Congruence: `f a b ≡ g c d` when f ≡ g, a ≡ c and b ≡ d.
bool TypeChecker::is_def_eq_app(Idx t, Idx s) {
  if (x_.kind(t) != ExprKind::App || x_.kind(s) != ExprKind::App) return false;
  const AppArgs ts = x_.get_app_args(t), ss = x_.get_app_args(s);
  if (ts.size() != ss.size() || !is_def_eq(x_.get_app_fn(t), x_.get_app_fn(s))) return false;
  for (size_t i = 0; i < ts.size(); ++i)
    if (!is_def_eq(ts[i], ss[i])) return false;
  return true;
}

// Proof irrelevance. If t is a proof of a proposition P, then t ≡ s exactly
// when s is a proof of P too: equal terms have equal types, and any two
// proofs of P are equal. If t is not a proof, this test cannot tell.
TypeChecker::LBool TypeChecker::is_def_eq_proof_irrel(Idx t, Idx s) {
  const Idx t_type = infer(t);
  if (!is_prop(t_type)) return LBool::Undef;
  return is_def_eq(t_type, infer(s)) ? LBool::True : LBool::False;
}

// Eta: `fun x => b ≡ s` when s is a function and `fun x => b ≡ fun x => s x`.
// The right side is s eta-expanded; then the binder rule compares b with s x.
// `s` is closed, so it can go under the new binder unchanged.
bool TypeChecker::try_eta_expansion_core(Idx t, Idx s) {
  if (x_.kind(t) != ExprKind::Lam || x_.kind(s) == ExprKind::Lam) return false;
  const Idx s_type = whnf(infer(s));
  if (x_.kind(s_type) != ExprKind::Pi) return false;
  const auto [domain, body, info] = x_.binder_of(s_type);
  // fun (x : domain) => s x
  return is_def_eq(t, x_.binder(ExprKind::Lam, domain, x_.app(s, x_.bvar(0)), info));
}

// A type is unit-like when it has exactly one element. Two kinds are:
//
//   ① a structure whose every field is a proof or of a unit-like type,
//       after the parameters are put in:
//         structure Foo (A B : Type) where
//           foo : B          -- Foo Nat Unit: yes, Foo Nat Nat: no
//           baz : True
//   ② a function type whose codomain is unit-like:  α → β → Unit
//
// Any two elements of such a type are equal by rules we already have.
// For ①, structure eta and then proof irrelevance or ① again, field by
// field: p ≡ Bar.mk p.1 ≡ Bar.mk q.1 ≡ q. For ②, eta and then the
// codomain: p ≡ fun x => p x ≡ fun x => q x ≡ q. Def eq needs the rule
// because those rules only start from a side that is already `S.mk ...`
// or `fun x => ...`; for two variables p and q it would never try them.
//
// The test computes, and cannot be a flag on the declaration: whether
// Foo is unit-like depends on its arguments, and a type may show its Pi
// or structure only after whnf (`id (α → id Unit)`). It ends: a field of
// a non-recursive structure has a type declared before the structure.
// As in the official kernel (lean4#15372).
bool TypeChecker::is_unit_like(Idx type) {
  // ②: take off the arrows. Later domains and the codomain may mention
  // the arguments, so each gets a variable.
  Idx t = whnf(type);
  while (x_.kind(t) == ExprKind::Pi) {
    const auto [domain, body, info] = x_.binder_of(t);
    t = whnf(x_.instantiate(body, x_.push_local(domain, kNone, info)));
  }

  // ①: t is `S a₁ … aₙ` for a structure S. Put the aᵢ in for the
  // parameters of `S.mk : (params) → (f₀ : A₀) → (f₁ : A₁ f₀) → … → S params`.
  const Idx S_const = x_.get_app_fn(t);
  if (x_.kind(S_const) != ExprKind::Const) return false;
  const Decl* S = find_decl(x_.const_name(S_const));
  if (!S || !is_non_rec_structure(*S)) return false;
  const AppArgs args = x_.get_app_args(t);
  const Decl* mk = find_decl(S->ctors[0]);
  if (!mk || !admitted(*mk) || args.size() != S->num_params) return false;
  Idx r = x_.instantiate_lparams(type_of(*mk), mk->lparams, x_.const_levels(S_const), lv_);
  for (const Idx a : args) {
    r = whnf(r);
    if (x_.kind(r) != ExprKind::Pi) return false;
    r = x_.instantiate(x_.binding_body(r), a);
  }

  // Each field: a proof, or of a unit-like type. A later field's type may
  // mention this one, so it gets a variable too.
  for (uint32_t i = 0; i < mk->num_fields; ++i) {
    r = whnf(r);
    if (x_.kind(r) != ExprKind::Pi) return false;
    const auto [domain, body, info] = x_.binder_of(r);
    if (!is_prop(domain) && !is_unit_like(domain)) return false;
    r = x_.instantiate(body, x_.push_local(domain, kNone, info));
  }
  return true;
}

// Unit eta: t ≡ s when their type is unit-like (above), so it has only one
// element. Both must have that type: check s's type too.
bool TypeChecker::is_def_eq_unit_like(Idx t, Idx s) {
  const Idx t_type = whnf(infer(t));
  if (!is_unit_like(t_type)) return false;
  return is_def_eq(t_type, infer(s));
}

// Structure eta: `s ≡ S.mk a b` when s.1 ≡ a and s.2 ≡ b. A structure is
// determined by its fields, so any s equals the structure built from its own
// projections. The types are compared first: for `S.mk a b` of another type
// the field-by-field test would be meaningless.
bool TypeChecker::try_eta_struct_core(Idx t, Idx s) {
  const Idx f = x_.get_app_fn(s);
  if (x_.kind(f) != ExprKind::Const) return false;
  const Decl* mk = find_decl(x_.const_name(f));
  if (!mk || mk->kind != DeclKind::Ctor) return false;
  const AppArgs args = x_.get_app_args(s);
  if (args.size() != mk->num_params + mk->num_fields) return false;
  const Decl* S = find_decl(mk->induct);
  if (!S || !is_non_rec_structure(*S)) return false;
  if (!is_def_eq(infer(t), infer(s))) return false;
  for (uint32_t i = mk->num_params; i < args.size(); ++i)
    if (!is_def_eq(x_.proj(mk->induct, i - mk->num_params, t), args[i])) return false;
  return true;
}

// `p.i a b`, a projection applied to arguments, computed with whnf_core
// (projections fully reduced). kNone if `e` is not one or does not change.
Idx TypeChecker::try_unfold_proj_app(Idx e) {
  if (x_.kind(x_.get_app_fn(e)) != ExprKind::Proj) return kNone;
  const Idx r = whnf_core(e);
  return r == e ? kNone : r;
}

// One step of lazy delta: unfold the side whose head definition is higher
// (see compare_hints), then whnf_core it. `t` and `s` are updated in place.
TypeChecker::Step TypeChecker::lazy_delta_reduction_step(Idx& t, Idx& s) {
  const Decl* dt = is_delta(t);
  const Decl* ds = is_delta(s);
  if (!dt && !ds) return Step::Unknown;  // neither side unfolds
  if (dt && !ds) {
    // Only t unfolds. But if s is a projection that computes, do that first:
    // unfolding t could go on for a long time, and `s` may get to t's shape
    // cheaply. (An official kernel performance fix.)
    if (const Idx r = try_unfold_proj_app(s); r != kNone)
      s = r;
    else
      t = whnf_core(unfold_definition(t), true);
  } else if (!dt && ds) {
    if (const Idx r = try_unfold_proj_app(t); r != kNone)
      t = r;
    else
      s = whnf_core(unfold_definition(s), true);
  } else {
    const int c = compare_hints(*dt, *ds);
    if (c < 0) {
      t = whnf_core(unfold_definition(t), true);
    } else if (c > 0) {
      s = whnf_core(unfold_definition(s), true);
    } else {
      // The same definition on both sides, applied: `f a ≡ f b`. Try a ≡ b
      // before unfolding f. If that fails, remember it, so a later step that
      // meets the same pair does not try again.
      if (dt == ds && x_.kind(t) == ExprKind::App && x_.kind(s) == ExprKind::App &&
          dt->hint == HintKind::Regular && !caches_.contains<CacheId::EqvFailure>(t, s)) {
        if (is_def_eq_levels(x_.get_app_fn(t), x_.get_app_fn(s)) && is_def_eq_args(t, s)) return Step::Equal;
        caches_.add<CacheId::EqvFailure>(t, s);
      }
      t = whnf_core(unfold_definition(t), true);
      s = whnf_core(unfold_definition(s), true);
    }
  }
  switch (quick_is_def_eq(t, s)) {
    case LBool::True: return Step::Equal;
    case LBool::False: return Step::Different;
    case LBool::Undef: return Step::Continue;
  }
  return Step::Continue;
}

TypeChecker::LBool TypeChecker::lazy_delta_reduction(Idx& t, Idx& s) {
  while (true) {
    // 5 ≡ succ x: compare 4 with x (literal.cpp).
    if (const LBool r = is_def_eq_offset(t, s); r != LBool::Undef) return r;
    // Nat.succ 4 or Nat.add 2 3 on one side, closed (or in eager mode):
    // compute it first.
    if ((!x_.has_fvar(t) && !x_.has_fvar(s)) || eager_reduce_) {
      if (const Idx v = reduce_nat(t); v != kNone) return is_def_eq_core(v, s) ? LBool::True : LBool::False;
      if (const Idx v = reduce_nat(s); v != kNone) return is_def_eq_core(t, v) ? LBool::True : LBool::False;
    }
    switch (lazy_delta_reduction_step(t, s)) {
      case Step::Continue: break;
      case Step::Unknown: return LBool::Undef;
      case Step::Equal: return LBool::True;
      case Step::Different: return LBool::False;
    }
  }
}

// `t.i ≡ s.i`, given the two structures t and s. Unfold them lazily, as for
// any two terms; when that stops, take field i if both show a constructor,
// and otherwise compare the structures themselves (equal structures have
// equal fields). Only a "yes" is final: the caller tries other rules on no.
bool TypeChecker::lazy_delta_proj_reduction(Idx& t, Idx& s, NameIdx sname, uint32_t idx) {
  while (true) {
    switch (lazy_delta_reduction_step(t, s)) {
      case Step::Continue: break;
      case Step::Equal: return true;
      case Step::Unknown:
      case Step::Different: {
        const Idx ft = reduce_proj_core(t, sname, idx), fs = reduce_proj_core(s, sname, idx);
        if (ft != kNone && fs != kNone) return is_def_eq_core(ft, fs);
        return is_def_eq_core(t, s);
      }
    }
  }
}

bool TypeChecker::is_def_eq_core(Idx t, Idx s) {
  LBool r = quick_is_def_eq(t, s);
  if (r != LBool::Undef) return r == LBool::True;

  // Proofs by reflection, as the official kernel: `decide p = true` is
  // proved by `Eq.refl true`. When s is Bool.true and t is closed (or in
  // eager mode), compute t all the way rather than lazily.
  if ((!x_.has_fvar(t) || eager_reduce_) && is_bool_true(s) && is_bool_true(whnf(t))) return true;

  // Compute both sides without delta. Projections are reduced cheaply here,
  // without unfolding the structure: for `a.1 ≡ b.1` we want to try a ≡ b
  // before unfolding a and b.
  Idx t_n = whnf_core(t, true), s_n = whnf_core(s, true);
  if (t_n != t || s_n != s) {
    r = quick_is_def_eq(t_n, s_n);
    if (r != LBool::Undef) return r == LBool::True;
  }

  // Proof irrelevance needs the types, and infer cannot do every term yet.
  // When it cannot, go on without this rule, but do not answer "different"
  // at the end: this rule might have said "equal".
  std::string irrel_unknown;
  try {
    r = is_def_eq_proof_irrel(t_n, s_n);
    if (r != LBool::Undef) return r == LBool::True;
  } catch (const NotImplemented& e) {
    irrel_unknown = e.what();
  }

  r = lazy_delta_reduction(t_n, s_n);
  if (r != LBool::Undef) return r == LBool::True;

  // Neither side unfolds any further. Compare them piece by piece.
  const ExprKind tk = x_.kind(t_n), sk = x_.kind(s_n);
  if (tk == ExprKind::Const && sk == ExprKind::Const && x_.const_name(t_n) == x_.const_name(s_n) &&
      is_def_eq_levels(t_n, s_n))
    return true;
  if (tk == ExprKind::FVar && sk == ExprKind::FVar && x_.fvar_id(t_n) == x_.fvar_id(s_n)) return true;
  if (tk == ExprKind::Proj && sk == ExprKind::Proj && x_.proj_sname(t_n) == x_.proj_sname(s_n) &&
      x_.proj_idx(t_n) == x_.proj_idx(s_n)) {
    Idx tc = x_.proj_expr(t_n), sc = x_.proj_expr(s_n);
    if (lazy_delta_proj_reduction(tc, sc, x_.proj_sname(t_n), x_.proj_idx(t_n))) return true;
  }

  // Now reduce projections fully (whnf on the structure). If that changes
  // anything, start over on the new terms.
  const Idx t_nn = whnf_core(t_n), s_nn = whnf_core(s_n);
  if (t_nn != t_n || s_nn != s_n) return is_def_eq_core(t_nn, s_nn);

  if (is_def_eq_app(t_n, s_n)) return true;
  if (try_eta_expansion(t_n, s_n)) return true;
  if (try_eta_struct(t_n, s_n)) return true;
  if (const LBool r = try_string_lit_expansion(t_n, s_n); r != LBool::Undef) return r == LBool::True;
  if (is_def_eq_unit_like(t_n, s_n)) return true;

  // About to answer "different". Decline when a missing rule could still
  // make the two equal.
  if (!irrel_unknown.empty()) throw NotImplemented(irrel_unknown);
  return false;
}

}  // namespace cxxlean
