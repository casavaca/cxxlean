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
//   * structure eta            ⟨p.1, p.2⟩ ≡ p                         (not yet)
//
// When a missing rule (structure eta, iota, literals) could still make the
// two sides equal, is_def_eq declines instead of answering "different". So a
// "false" means false.
//
// The order of the work follows the official kernel's is_def_eq_core:
// cheap tests first, then whnf_core on both sides (no delta), then unfold
// definitions one at a time ("lazy delta"), and only then compare the stuck
// terms piece by piece. The reason for laziness: `f a ≡ f b` is often true
// because a ≡ b, and that is much cheaper to find than unfolding f.
#include "typecheck.hpp"

namespace cxxlean {

namespace {

// One key for the unordered pair {t, s}.
uint64_t pair_key(Idx t, Idx s) {
  if (t > s) std::swap(t, s);
  return (uint64_t{t} << 32) | s;
}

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

bool is_lit(ExprKind k) { return k == ExprKind::NatLit || k == ExprKind::StrLit; }

}  // namespace

bool TypeChecker::is_def_eq(Idx t, Idx s) {
  if (eqv_success_.count(pair_key(t, s))) return true;
  const bool r = is_def_eq_core(t, s);
  if (r) eqv_success_.insert(pair_key(t, s));
  return r;
}

// The cases that need no computation. Undef: this test cannot tell.
TypeChecker::LBool TypeChecker::quick_is_def_eq(Idx t, Idx s) {
  if (t == s) return LBool::True;
  const ExprKind k = x_.kind(t);
  if (k != x_.kind(s)) return LBool::Undef;
  auto lbool = [](bool b) { return b ? LBool::True : LBool::False; };
  switch (k) {
    case ExprKind::Lam:
    case ExprKind::Pi: return lbool(is_def_eq_binding(t, s));
    case ExprKind::Sort: return lbool(lv_.is_equivalent(x_.sort_level(t), x_.sort_level(s)));
    case ExprKind::MData: return lbool(is_def_eq(x_.mdata_expr(t), x_.mdata_expr(s)));
    case ExprKind::NatLit:
    case ExprKind::StrLit: return lbool(x_.lit_value(t) == x_.lit_value(s));
    // The official kernel starts with a structural `t == s`, which its hashes
    // make cheap. Without hashes we only catch the two leaf cases here; equal
    // compound terms are found by congruence later.
    case ExprKind::Const:
      if (x_.const_name(t) == x_.const_name(s) && is_def_eq_levels(t, s)) return LBool::True;
      return LBool::Undef;
    case ExprKind::FVar: return x_.fvar_id(t) == x_.fvar_id(s) ? LBool::True : LBool::Undef;
    default: return LBool::Undef;
  }
}

// `(x : A) → B ≡ (x : A') → B'`: A ≡ A', then B ≡ B' with a fresh x : A' put
// in for the bound variable on both sides. Lambdas the same way.
bool TypeChecker::is_def_eq_binding(Idx t, Idx s) {
  const Exprs::Binder bt = x_.binder_of(t), bs = x_.binder_of(s);
  if (!is_def_eq(bt.domain, bs.domain)) return false;
  // A body without loose bvars does not use its variable: compare it as is.
  if (x_.loose_bvar_range(bt.body) == 0 && x_.loose_bvar_range(bs.body) == 0) return is_def_eq(bt.body, bs.body);
  const Idx x = x_.push_local(bs.name, bs.domain);
  return is_def_eq(x_.instantiate(bt.body, x), x_.instantiate(bs.body, x));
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
  const std::vector<Idx> ts = x_.get_app_args(t), ss = x_.get_app_args(s);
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
  const auto [name, domain, body, info] = x_.binder_of(s_type);
  // fun (x : domain) => s x
  return is_def_eq(t, x_.binder(ExprKind::Lam, name, domain, x_.app(s, x_.bvar(0)), info));
}

// Unit eta: a structure with no fields has exactly one element, so any two
// terms of that type are equal (for example any two `u v : Unit`).
bool TypeChecker::is_def_eq_unit_like(Idx t, Idx s) {
  const Idx t_type = whnf(infer(t));
  const Idx f = x_.get_app_fn(t_type);
  if (x_.kind(f) != ExprKind::Const) return false;
  const Decl* I = find_decl(x_.const_name(f));
  if (!I || !is_non_rec_structure(*I)) return false;
  const Decl* ctor = find_decl(I->ctors[0]);
  if (!ctor || ctor->num_fields != 0) return false;
  return is_def_eq(t_type, infer(s));
}

// `S.mk a b`, the constructor of a structure applied to all its parameters
// and fields. Against something else, only structure eta could make it equal.
bool TypeChecker::is_structure_mk(Idx e) const {
  const Idx f = x_.get_app_fn(e);
  if (x_.kind(f) != ExprKind::Const) return false;
  const Decl* ctor = find_decl(x_.const_name(f));
  if (!ctor || ctor->kind != DeclKind::Ctor) return false;
  const Decl* I = find_decl(ctor->induct);
  return I && is_non_rec_structure(*I) && x_.get_app_args(e).size() == ctor->num_params + ctor->num_fields;
}

// One step of lazy delta: unfold the side whose head definition is higher
// (see compare_hints), then whnf_core it. `t` and `s` are updated in place.
TypeChecker::Step TypeChecker::lazy_delta_reduction_step(Idx& t, Idx& s) {
  const Decl* dt = is_delta(t);
  const Decl* ds = is_delta(s);
  if (!dt && !ds) return Step::Unknown;  // neither side unfolds
  const int c = !dt ? 1 : !ds ? -1 : compare_hints(*dt, *ds);
  if (c < 0) {
    t = whnf_core(unfold_definition(t));
  } else if (c > 0) {
    s = whnf_core(unfold_definition(s));
  } else {
    // The same definition on both sides, applied: `f a ≡ f b`. Try a ≡ b
    // before unfolding f. If that fails, remember it, so a later step that
    // meets the same pair does not try again.
    if (dt == ds && x_.kind(t) == ExprKind::App && x_.kind(s) == ExprKind::App &&
        dt->hint == HintKind::Regular && !eqv_failure_.count(pair_key(t, s))) {
      if (is_def_eq_levels(x_.get_app_fn(t), x_.get_app_fn(s)) && is_def_eq_args(t, s)) return Step::Equal;
      eqv_failure_.insert(pair_key(t, s));
    }
    t = whnf_core(unfold_definition(t));
    s = whnf_core(unfold_definition(s));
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
    switch (lazy_delta_reduction_step(t, s)) {
      case Step::Continue: break;
      case Step::Unknown: return LBool::Undef;
      case Step::Equal: return LBool::True;
      case Step::Different: return LBool::False;
    }
  }
}

bool TypeChecker::is_def_eq_core(Idx t, Idx s) {
  LBool r = quick_is_def_eq(t, s);
  if (r != LBool::Undef) return r == LBool::True;

  // Compute both sides without delta: beta, and later the other rules.
  Idx t_n = whnf_core(t), s_n = whnf_core(s);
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
  if (is_def_eq_app(t_n, s_n)) return true;
  if (try_eta_expansion(t_n, s_n)) return true;
  if (is_def_eq_unit_like(t_n, s_n)) return true;

  // About to answer "different". Decline when a missing rule could still
  // make the two equal.
  if (is_structure_mk(t_n) != is_structure_mk(s_n)) throw NotImplemented("def eq: structure eta");
  if (is_lit(tk) || is_lit(sk)) throw NotImplemented("def eq: literals");
  decline_if_stuck(t_n);
  decline_if_stuck(s_n);
  if (!irrel_unknown.empty()) throw NotImplemented(irrel_unknown);
  return false;
}

}  // namespace cxxlean
