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

Idx TypeChecker::whnf_core(Idx e, bool cheap_proj) {
  switch (x_.kind(e)) {
    case ExprKind::App: {
      const Idx fn = x_.app_fn(e), arg = x_.app_arg(e);
      // Put the function in whnf first: in `(f a) b` the lambda that `b`
      // goes into may only appear after `f a` is reduced.
      const Idx f = whnf_core(fn, cheap_proj);
      if (x_.kind(f) == ExprKind::Lam) {
        // beta. The argument is closed, as `instantiate` requires.
        return whnf_core(x_.instantiate(x_.binding_body(f), arg), cheap_proj);
      }
      return f == fn ? e : x_.app(f, arg);
    }
    case ExprKind::Proj: {
      const Idx r = reduce_proj(e, cheap_proj);
      return r == kNone ? e : whnf_core(r, cheap_proj);
    }
    case ExprKind::MData: return whnf_core(x_.mdata_expr(e), cheap_proj);
    case ExprKind::Let:  // zeta. The value is closed, as `instantiate` requires.
      return whnf_core(x_.instantiate(x_.let_body(e), x_.let_value(e)), cheap_proj);
    case ExprKind::FVar: {
      // zeta for a variable made by infer_let: it stands for its value.
      const Idx value = x_.local(e).value;
      return value == kNone ? e : whnf_core(value, cheap_proj);
    }
    default:
      // Sort, Pi, Lam, Const, BVar and literals are already in whnf as far
      // as whnf_core goes. A Const may still unfold: that is delta, below.
      return e;
  }
}

// proj. Computes the structure under `p.i` until it shows its constructor,
// and returns field i; kNone when it does not get there.
Idx TypeChecker::reduce_proj(Idx e, bool cheap_proj) {
  const Idx p = x_.proj_expr(e);
  const Idx c = cheap_proj ? whnf_core(p, cheap_proj) : whnf(p);
  return reduce_proj_core(c, x_.proj_sname(e), x_.proj_idx(e));
}

// Field idx of `c`, when c is `S.mk params fields` for the structure `sname`.
Idx TypeChecker::reduce_proj_core(Idx c, Idx sname, uint32_t idx) {
  if (x_.kind(c) == ExprKind::StrLit) throw NotImplemented("whnf: projection of a string literal");
  const Idx mk = x_.get_app_fn(c);
  if (x_.kind(mk) != ExprKind::Const) return kNone;
  const Decl* ctor = find_decl(x_.const_name(mk));
  // A constructor of another type can only come from an ill-typed term,
  // which infer_proj rejects; do not project it.
  if (!ctor || ctor->kind != DeclKind::Ctor || ctor->induct != sname) return kNone;
  const std::vector<Idx> args = x_.get_app_args(c);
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
