#include "typecheck.hpp"

namespace cxxlean {

Idx TypeChecker::infer(Idx e) {
  if (auto it = infer_cache_.find(e); it != infer_cache_.end()) return it->second;
  const ExprNode n = x_[e];
  Idx t;
  switch (n.kind) {
    case ExprKind::Sort: t = x_.sort(lv_.succ(n.a)); break;
    case ExprKind::Const: t = infer_const(e); break;
    case ExprKind::FVar: t = x_.local(e).type; break;
    case ExprKind::App: t = infer_app(e); break;
    case ExprKind::Lam: t = infer_lambda(e); break;
    case ExprKind::Pi: t = infer_pi(e); break;
    case ExprKind::MData: t = infer(n.a); break;
    case ExprKind::BVar:
      // Binders are opened with FVars before the checker goes under them, so
      // a bvar here is not bound by anything.
      throw KernelError("loose bound variable #" + std::to_string(n.a));
    default: throw NotImplemented("infer: let, literals and projections");
  }
  return infer_cache_[e] = t;
}

Idx TypeChecker::infer_const(Idx e) {
  const ExprNode n = x_[e];
  const Decl* found = find_decl(n.a);
  if (!found) throw KernelError("unknown constant " + ex_.name_to_string(n.a));
  const Decl& d = *found;
  if (d.lparams.size() != n.c)
    throw KernelError(ex_.name_to_string(n.a) + " expects " + std::to_string(d.lparams.size()) +
                      " universe levels, got " + std::to_string(n.c));
  return x_.instantiate_lparams(d.type, d.lparams, x_.const_levels(e), lv_);
}

Idx TypeChecker::infer_app(Idx e) {
  const ExprNode n = x_[e];  // a = function, b = argument
  const ExprNode pi = x_[ensure_pi(infer(n.a))];
  // The result type is the codomain with the argument put in for the bound
  // variable. The argument is closed, as `instantiate` requires.
  return x_.instantiate(pi.c, n.b);
}

Idx TypeChecker::infer_lambda(Idx e) {
  const ExprNode n = x_[e];  // a = name, b = binder type, c = body
  // Open the body with a fresh `x : A`, find the body's type B, then close B
  // over x again: that gives `(x : A) → B`.
  const Idx x = x_.push_local(n.a, n.b);
  const Idx body_type = infer(x_.instantiate(n.c, x));
  return x_.binder(ExprKind::Pi, n.a, n.b, x_.abstract(body_type, x), n.bi);
}

Idx TypeChecker::infer_pi(Idx e) {
  const ExprNode n = x_[e];
  const Idx u = ensure_sort(infer(n.b));
  const Idx x = x_.push_local(n.a, n.b);
  const Idx v = ensure_sort(infer(x_.instantiate(n.c, x)));
  return x_.sort(lv_.imax(u, v));
}

Idx TypeChecker::ensure_sort(Idx t) {
  if (x_.kind(t) == ExprKind::Sort) return x_[t].a;  // the common case, no work
  const Idx r = whnf(t);
  if (x_.kind(r) == ExprKind::Sort) return x_[r].a;
  throw KernelError("type expected");
}

bool TypeChecker::is_prop(Idx type) {
  // The level must be zero up to normalization: `Sort (imax 1 0)` is Prop
  // without being written `Sort 0`. The official kernel notes that a purely
  // syntactic test here is unsound: it would let a projection take data out
  // of a proof.
  return lv_.kind(lv_.normalize(ensure_sort(infer(type)))) == LevelKind::Zero;
}

Idx TypeChecker::ensure_pi(Idx t) {
  if (x_.kind(t) == ExprKind::Pi) return t;
  const Idx r = whnf(t);
  if (x_.kind(r) == ExprKind::Pi) return r;
  throw KernelError("function expected");
}

}  // namespace cxxlean
