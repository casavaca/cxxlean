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
//   zeta   let x := v; b    ⇒  b[x := v]                     (not yet)
//   proj   (mk a b).1       ⇒  a                              (not yet)
//   iota   a recursor applied to a constructor ⇒ the matching rule (not yet)
//
// As in the official kernel, the work is split in two. `whnf_core` applies
// every rule except delta; `whnf` alternates it with one delta step until
// neither changes anything. Keeping delta apart matters later: definitional
// equality wants to unfold definitions one at a time, lazily.
//
// The rules that are not written yet throw NotImplemented when they would
// apply, so a result of `whnf` is never a term that some missing rule could
// still reduce. That keeps a "not a Sort" or "not a Pi" answer trustworthy.
#include "typecheck.hpp"

namespace cxxlean {

Idx TypeChecker::whnf_core(Idx e) {
  switch (x_.kind(e)) {
    case ExprKind::App: {
      const Idx fn = x_.app_fn(e), arg = x_.app_arg(e);
      // Put the function in whnf first: in `(f a) b` the lambda that `b`
      // goes into may only appear after `f a` is reduced.
      const Idx f = whnf_core(fn);
      if (x_.kind(f) == ExprKind::Lam) {
        // beta. The argument is closed, as `instantiate` requires.
        return whnf_core(x_.instantiate(x_.binding_body(f), arg));
      }
      return f == fn ? e : x_.app(f, arg);
    }
    case ExprKind::MData: return whnf_core(x_.mdata_expr(e));
    case ExprKind::Let: throw NotImplemented("whnf: let (zeta)");
    case ExprKind::Proj: throw NotImplemented("whnf: projections");
    default:
      // Sort, Pi, Lam, Const, FVar, BVar and literals are already in whnf as
      // far as whnf_core goes. A Const may still unfold: that is delta, below.
      return e;
  }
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
  return x_.instantiate_lparams(d->value, d->lparams, x_.const_levels(e), lv_);
}

// `e` is stuck: no rule we have applies. With iota missing, a recursor
// applied to arguments may be stuck only because of us; so may `Quot.lift`
// and `Quot.ind`, which have their own reduction rule. Rather than answer
// as if `e` were final, decline.
void TypeChecker::decline_if_stuck(Idx e) const {
  const Idx f = x_.get_app_fn(e);
  if (f == e || x_.kind(f) != ExprKind::Const) return;
  const Decl* found = find_decl(x_.const_name(f));
  if (!found) return;
  const Decl& d = *found;
  if (d.kind == DeclKind::Rec) throw NotImplemented("whnf: recursors (iota)");
  if (d.kind == DeclKind::Quot && (d.quot == QuotKind::Lift || d.quot == QuotKind::Ind))
    throw NotImplemented("whnf: Quot.lift and Quot.ind");
}

Idx TypeChecker::whnf(Idx e) {
  switch (x_.kind(e)) {
    case ExprKind::Sort:
    case ExprKind::Pi:
    case ExprKind::Lam:
    case ExprKind::FVar:
    case ExprKind::BVar:
    case ExprKind::NatLit:
    case ExprKind::StrLit: return e;  // nothing to do, and not worth a cache entry
    default: break;
  }
  if (auto it = whnf_cache_.find(e); it != whnf_cache_.end()) return it->second;

  Idx t = e;
  while (true) {
    t = whnf_core(t);
    const Idx next = unfold_definition(t);
    if (next == kNone) break;
    t = next;
  }

  decline_if_stuck(t);
  return whnf_cache_[e] = t;
}

}  // namespace cxxlean
