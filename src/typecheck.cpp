#include "typecheck.hpp"

namespace cxxlean {

Idx TypeChecker::infer(Idx e) {
  if (auto it = infer_cache_.find(e); it != infer_cache_.end()) return it->second;
  Idx t;
  switch (x_.kind(e)) {
    case ExprKind::Sort: t = x_.sort(lv_.succ(x_.sort_level(e))); break;
    case ExprKind::Const: t = infer_const(e); break;
    case ExprKind::FVar: t = x_.local(e).type; break;
    case ExprKind::App: t = infer_app(e); break;
    case ExprKind::Lam: t = infer_lambda(e); break;
    case ExprKind::Pi: t = infer_pi(e); break;
    case ExprKind::Proj: t = infer_proj(e); break;
    case ExprKind::MData: t = infer(x_.mdata_expr(e)); break;
    case ExprKind::BVar:
      // Binders are opened with FVars before the checker goes under them, so
      // a bvar here is not bound by anything.
      throw KernelError("loose bound variable #" + std::to_string(x_.bvar_idx(e)));
    default: throw NotImplemented("infer: let and literals");
  }
  return infer_cache_[e] = t;
}

Idx TypeChecker::infer_const(Idx e) {
  const Idx name = x_.const_name(e);
  const Decl* d = find_decl(name);
  if (!d) throw KernelError("unknown constant " + ex_.name_to_string(name));
  if (d->lparams.size() != x_.const_num_levels(e))
    throw KernelError(ex_.name_to_string(name) + " expects " + std::to_string(d->lparams.size()) +
                      " universe levels, got " + std::to_string(x_.const_num_levels(e)));
  return x_.instantiate_lparams(d->type, d->lparams, x_.const_levels(e), lv_);
}

Idx TypeChecker::infer_app(Idx e) {
  const Idx f_type = ensure_pi(infer(x_.app_fn(e)));
  // The result type is the codomain with the argument put in for the bound
  // variable. The argument is closed, as `instantiate` requires.
  return x_.instantiate(x_.binding_body(f_type), x_.app_arg(e));
}

Idx TypeChecker::infer_lambda(Idx e) {
  const auto [name, domain, body, info] = x_.binder_of(e);
  // Open the body with a fresh `x : A`, find the body's type B, then close B
  // over x again: that gives `(x : A) → B`.
  const Idx x = x_.push_local(name, domain);
  const Idx body_type = infer(x_.instantiate(body, x));
  return x_.binder(ExprKind::Pi, name, domain, x_.abstract(body_type, x), info);
}

Idx TypeChecker::infer_pi(Idx e) {
  const auto [name, domain, body, info] = x_.binder_of(e);
  const Idx u = ensure_sort(infer(domain));
  const Idx x = x_.push_local(name, domain);
  const Idx v = ensure_sort(infer(x_.instantiate(body, x)));
  return x_.sort(lv_.imax(u, v));
}

// `p.i`, where p : S a₁ … aₙ and S is a structure with constructor
//
//   S.mk : (params) → (f₀ : A₀) → (f₁ : A₁ f₀) → … → S params
//
// The type of field i is Aᵢ, with the parameters set to a₁ … aₙ, and with
// each earlier field fⱼ that Aᵢ mentions set to p.j. So walk down the
// constructor's type: put in the parameters, then the earlier fields, and
// read off the domain at position i.
//
// When S is a proposition, p is a proof and carries no data, so only fields
// that are themselves proofs may be taken out of it. Otherwise a projection
// could tell two proofs of S apart, and proof irrelevance says it cannot.
Idx TypeChecker::infer_proj(Idx e) {
  const Idx sname = x_.proj_sname(e), p = x_.proj_expr(e);
  const uint32_t idx = x_.proj_idx(e);
  const Idx type = whnf(infer(p));
  const Idx I = x_.get_app_fn(type);
  const std::vector<Idx> args = x_.get_app_args(type);
  auto invalid = [&] { return KernelError("invalid projection " + ex_.name_to_string(sname) + "." + std::to_string(idx)); };
  if (x_.kind(I) != ExprKind::Const || x_.const_name(I) != sname) throw invalid();
  const Decl* S = find_decl(sname);
  if (!S || S->kind != DeclKind::Induct || S->ctors.size() != 1 ||
      args.size() != S->num_params + S->num_indices)
    throw invalid();
  const Decl* mk = find_decl(S->ctors[0]);
  if (!mk) throw invalid();

  Idx r = x_.instantiate_lparams(mk->type, mk->lparams, x_.const_levels(I), lv_);
  for (uint32_t i = 0; i < S->num_params; ++i) {  // the parameters
    r = whnf(r);
    if (x_.kind(r) != ExprKind::Pi) throw invalid();
    r = x_.instantiate(x_.binding_body(r), args[i]);
  }
  const bool is_prop_type = is_prop(type);
  for (uint32_t i = 0; i < idx; ++i) {  // the fields before field idx
    r = whnf(r);
    if (x_.kind(r) != ExprKind::Pi) throw invalid();
    const Idx body = x_.binding_body(r);
    if (x_.loose_bvar_range(body) > 0) {
      // A later field's type mentions field i. If S is a proposition, field i
      // must be a proof, or the type of field idx would depend on data.
      if (is_prop_type && !is_prop(x_.binding_domain(r))) throw invalid();
      r = x_.instantiate(body, x_.proj(sname, i, p));
    } else {
      r = body;
    }
  }
  r = whnf(r);
  if (x_.kind(r) != ExprKind::Pi) throw invalid();
  r = x_.binding_domain(r);
  if (is_prop_type && !is_prop(r)) throw invalid();
  return r;
}

Idx TypeChecker::ensure_sort(Idx t) {
  if (x_.kind(t) == ExprKind::Sort) return x_.sort_level(t);  // the common case, no work
  const Idx r = whnf(t);
  if (x_.kind(r) == ExprKind::Sort) return x_.sort_level(r);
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
