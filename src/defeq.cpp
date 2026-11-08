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
//   * proof irrelevance        two proofs of the same proposition    (not yet)
//   * eta                      fun x => f x ≡ f                       (not yet)
//   * structure eta            ⟨p.1, p.2⟩ ≡ p                         (not yet)
//
// Until the last three exist, a "false" from is_def_eq may be one of them
// missing, so the checks in infer stay off. When a term is stuck on a
// reduction rule we do not have yet (iota, literals) or the two sides call
// for eta, it declines instead.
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
  const ExprNode m = x_[t], n = x_[s];
  if (m.kind != n.kind) return LBool::Undef;
  auto lbool = [](bool b) { return b ? LBool::True : LBool::False; };
  switch (m.kind) {
    case ExprKind::Lam:
    case ExprKind::Pi: return lbool(is_def_eq_binding(t, s));
    case ExprKind::Sort: return lbool(lv_.is_equivalent(m.a, n.a));
    case ExprKind::MData: return lbool(is_def_eq(m.a, n.a));
    case ExprKind::NatLit: return lbool(ex_.nat_lits[m.a] == ex_.nat_lits[n.a]);
    case ExprKind::StrLit: return lbool(ex_.strings[m.a] == ex_.strings[n.a]);
    // The official kernel starts with a structural `t == s`, which its hashes
    // make cheap. Without hashes we only catch the two leaf cases here; equal
    // compound terms are found by congruence later.
    case ExprKind::Const:
      if (m.a == n.a && is_def_eq_levels(t, s)) return LBool::True;
      return LBool::Undef;
    case ExprKind::FVar: return m.a == n.a ? LBool::True : LBool::Undef;
    default: return LBool::Undef;
  }
}

// `(x : A) → B ≡ (x : A') → B'`: A ≡ A', then B ≡ B' with a fresh x : A' put
// in for the bound variable on both sides. Lambdas the same way.
bool TypeChecker::is_def_eq_binding(Idx t, Idx s) {
  const ExprNode m = x_[t], n = x_[s];
  if (!is_def_eq(m.b, n.b)) return false;
  // A body without loose bvars does not use its variable: compare it as is.
  if (x_.loose_bvar_range(m.c) == 0 && x_.loose_bvar_range(n.c) == 0) return is_def_eq(m.c, n.c);
  const Idx x = x_.push_local(n.a, n.b);
  return is_def_eq(x_.instantiate(m.c, x), x_.instantiate(n.c, x));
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
    const ExprNode m = x_[t], n = x_[s];
    if (!is_def_eq(m.b, n.b)) return false;
    t = m.a;
    s = n.a;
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

  // (proof irrelevance goes here)

  r = lazy_delta_reduction(t_n, s_n);
  if (r != LBool::Undef) return r == LBool::True;

  // Neither side unfolds any further. Compare them piece by piece.
  const ExprNode m = x_[t_n], n = x_[s_n];
  if (m.kind == ExprKind::Const && n.kind == ExprKind::Const && m.a == n.a && is_def_eq_levels(t_n, s_n))
    return true;
  if (m.kind == ExprKind::FVar && n.kind == ExprKind::FVar && m.a == n.a) return true;
  if (is_def_eq_app(t_n, s_n)) return true;

  // About to answer "different". Decline when a missing rule could still
  // make the two equal. (Both sides lambdas is decided by quick_is_def_eq.)
  if (m.kind == ExprKind::Lam || n.kind == ExprKind::Lam) throw NotImplemented("def eq: eta");
  if (is_lit(m.kind) || is_lit(n.kind)) throw NotImplemented("def eq: literals");
  decline_if_stuck(t_n);
  decline_if_stuck(s_n);
  return false;
}

}  // namespace cxxlean
