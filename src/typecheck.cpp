#include "typecheck.hpp"

#include <algorithm>

namespace cxxlean {

Idx TypeChecker::infer_type_core(Idx e, bool infer_only) {
  IdxMap& cache = infer_cache_[infer_only];
  if (const Idx* r = cache.find(e)) return *r;
  // What inferring e makes (the bodies of binders opened with a fresh
  // variable, …) is garbage once its type is known, except the type: a
  // region, collected on the way out (collect.cpp).
  Region region = open_region();
  Idx t = kNone;
  switch (x_.kind(e)) {
    case ExprKind::Sort:
      if (!infer_only) check_level(x_.sort_level(e));
      t = x_.sort(lv_.succ(x_.sort_level(e)));
      break;
    case ExprKind::Const: t = infer_const(e, infer_only); break;
    case ExprKind::FVar: t = x_.local(e).type; break;
    case ExprKind::App: t = infer_app(e, infer_only); break;
    case ExprKind::Lam: t = infer_lambda(e, infer_only); break;
    case ExprKind::Pi: t = infer_pi(e, infer_only); break;
    case ExprKind::Proj: t = infer_proj(e, infer_only); break;
    case ExprKind::Let: t = infer_let(e, infer_only); break;
    case ExprKind::MData: t = infer_type_core(x_.mdata_expr(e), infer_only); break;
    case ExprKind::BVar:
      // Binders are opened with FVars before the checker goes under them, so
      // a bvar here is not bound by anything.
      throw KernelError("loose bound variable #" + std::to_string(x_.bvar_idx(e)));
    case ExprKind::NatLit:
    case ExprKind::StrLit: t = infer_lit(e); break;
  }
  collect(region, {&t});
  cache.insert(e, t);
  return t;
}

void TypeChecker::check_level(Idx l) const {
  const LevelNode& n = ex_.levels[l];
  switch (n.kind) {
    case LevelKind::Zero: return;
    case LevelKind::Param:
      if (!lparams_ || std::find(lparams_->begin(), lparams_->end(), lv_.param_name(l)) == lparams_->end())
        throw KernelError("undeclared universe parameter " + ex_.name_to_string(lv_.param_name(l)));
      return;
    case LevelKind::Succ: check_level(n.a); return;
    case LevelKind::Max:
    case LevelKind::IMax:
      check_level(n.a);
      check_level(n.b);
      return;
  }
}

Idx TypeChecker::infer_const(Idx e, bool infer_only) {
  const NameIdx name = x_.const_name(e);
  const Decl* d = find_decl(name);
  if (!d) throw KernelError("unknown constant " + ex_.name_to_string(name));
  if (d->lparams.size() != x_.const_num_levels(e))
    throw KernelError(ex_.name_to_string(name) + " expects " + std::to_string(d->lparams.size()) +
                      " universe levels, got " + std::to_string(x_.const_num_levels(e)));
  if (!infer_only) {
    // A declaration may only use the ones before it: the official kernel
    // adds them to its environment one at a time, in file order.
    if (!admitted(*d))
      throw KernelError("unknown constant " + ex_.name_to_string(name) + " (declared later)");
    // Unsafe and partial definitions may loop or lie about their type, so a
    // safe declaration must not rest on them.
    if (d->safety == Safety::Unsafe && safety_ != Safety::Unsafe)
      throw KernelError("a safe declaration uses the unsafe " + ex_.name_to_string(name));
    if (d->safety == Safety::Partial && safety_ == Safety::Safe)
      throw KernelError("a safe declaration uses the partial " + ex_.name_to_string(name));
    for (Idx l : x_.const_levels(e)) check_level(l);
  }
  return x_.instantiate_lparams(type_of(*d), d->lparams, x_.const_levels(e), lv_);
}

Idx TypeChecker::infer_app(Idx e, bool infer_only) {
  // `f a₁ … aₙ` at once, as the official kernel does when only inferring:
  // walk down the Pis of f's type, and put the arguments in only when a Pi
  // has to be computed (ensure_pi), and at the end. Checking, each aᵢ must
  // have the type of its domain, with a₁ … aᵢ₋₁ put in: only the domain is
  // made, not the rest of the type. (Taking the arguments one at a time,
  // as the official kernel does when checking, makes the rest of the type
  // again for every argument: n times for n arguments.)
  const AppArgs args = x_.get_app_args(e);
  Idx f_type = infer_type_core(x_.get_app_fn(e), infer_only);
  uint32_t j = 0;  // args[j…i) are not put in yet
  for (uint32_t i = 0; i < args.size(); ++i) {
    if (x_.kind(f_type) != ExprKind::Pi) {
      f_type = ensure_pi(x_.instantiate_rev(f_type, i - j, args.data() + j));
      j = i;
    }
    if (!infer_only) check_arg(args[i], x_.instantiate_rev(x_.binding_domain(f_type), i - j, args.data() + j));
    f_type = x_.binding_body(f_type);
  }
  return x_.instantiate_rev(f_type, static_cast<uint32_t>(args.size()) - j, args.data() + j);
}

// `f a` is well typed when the type of a is the domain of f.
void TypeChecker::check_arg(Idx a, Idx domain) {
  const Idx a_type = infer_type_core(a, false);
  // `eagerReduce _ a`: compare in eager mode (eager_reduce_).
  const Idx head = x_.get_app_fn(a);
  const bool eager = x_.kind(head) == ExprKind::Const && x_.const_name(head) == lit_consts().eager_reduce &&
                     lit_.eager_reduce != NameIdx::None && x_.get_app_args(a).size() == 2;
  const bool saved = eager_reduce_;
  eager_reduce_ = saved || eager;
  bool ok;
  try {
    ok = is_def_eq(a_type, domain);
  } catch (...) {
    eager_reduce_ = saved;
    throw;
  }
  eager_reduce_ = saved;
  if (!ok) throw KernelError("application type mismatch");
}

// A run of binders is opened all at once, as in the official kernel: a
// fresh variable for each, whose type is the binder's domain with the
// variables before it put in (instantiate_rev), and the body opened once at
// the end. Opening the body at every binder would copy it once per binder:
// for a run of n binders, n copies of what is under them.
//
// fun (x₁ : A₁) … (xₙ : Aₙ) => b  :  (x₁ : A₁) → … → (xₙ : Aₙ) → B
// where B is the type of b. Each domain must be a type; check it before its
// variable is made.
Idx TypeChecker::infer_lambda(Idx e, bool infer_only) {
  std::vector<Idx> xs;
  while (x_.kind(e) == ExprKind::Lam) {
    const auto [domain, body, info] = x_.binder_of(e);
    const Idx d = x_.instantiate_rev(domain, static_cast<uint32_t>(xs.size()), xs.data());
    if (!infer_only) ensure_sort(infer_type_core(d, false));
    xs.push_back(x_.push_local(d, kNone, info));
    e = body;
  }
  const Idx b = x_.instantiate_rev(e, static_cast<uint32_t>(xs.size()), xs.data());
  return x_.mk_pi(xs, infer_type_core(b, infer_only));
}

// (x₁ : A₁) → … → (xₙ : Aₙ) → B  :  Sort (imax u₁ (imax u₂ … (imax uₙ v)))
// where Aᵢ : Sort uᵢ and B : Sort v.
Idx TypeChecker::infer_pi(Idx e, bool infer_only) {
  std::vector<Idx> xs, us;
  while (x_.kind(e) == ExprKind::Pi) {
    const auto [domain, body, info] = x_.binder_of(e);
    const Idx d = x_.instantiate_rev(domain, static_cast<uint32_t>(xs.size()), xs.data());
    us.push_back(ensure_sort(infer_type_core(d, infer_only)));
    xs.push_back(x_.push_local(d, kNone, info));
    e = body;
  }
  const Idx b = x_.instantiate_rev(e, static_cast<uint32_t>(xs.size()), xs.data());
  Idx r = ensure_sort(infer_type_core(b, infer_only));
  for (size_t i = us.size(); i-- > 0;) r = lv_.imax(us[i], r);
  return x_.sort(r);
}

// `let x : T := v; b`. Like a lambda applied at once, `(fun x : T => b) v`,
// except that inside b, x is known to be v: the body may rely on it, and
// whnf replaces x by v when it needs to (zeta). So open the body with a let
// variable that carries its value. The body's type B may mention x; put v
// back in for it, which gives B[x := v]. A run of lets is opened at once,
// as a run of lambdas is.
Idx TypeChecker::infer_let(Idx e, bool infer_only) {
  std::vector<Idx> xs, vs;
  while (x_.kind(e) == ExprKind::Let) {
    const uint32_t n = static_cast<uint32_t>(xs.size());
    const Idx type = x_.instantiate_rev(x_.let_type(e), n, xs.data());
    const Idx value = x_.instantiate_rev(x_.let_value(e), n, xs.data());
    if (!infer_only) {
      ensure_sort(infer_type_core(type, false));  // T is a type
      if (!is_def_eq(infer_type_core(value, false), type))  // v : T
        throw KernelError("let: the value's type does not match the declared type");
    }
    xs.push_back(x_.push_local(type, value));
    vs.push_back(value);
    e = x_.let_body(e);
  }
  Idx r = infer_type_core(x_.instantiate_rev(e, static_cast<uint32_t>(xs.size()), xs.data()), infer_only);
  // B[xₙ := vₙ] … [x₁ := v₁], innermost first: vᵢ may mention the x's
  // before it, which the later steps then replace. Only an x that B
  // mentions costs a walk.
  for (size_t i = xs.size(); i-- > 0;)
    if (const Idx a = x_.abstract(r, xs[i]); a != r) r = x_.instantiate(a, vs[i]);
  return r;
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
Idx TypeChecker::infer_proj(Idx e, bool infer_only) {
  const NameIdx sname = x_.proj_sname(e);
  const Idx p = x_.proj_expr(e);
  const uint32_t idx = x_.proj_idx(e);
  const Idx type = whnf(infer_type_core(p, infer_only));
  const Idx I = x_.get_app_fn(type);
  const AppArgs args = x_.get_app_args(type);
  auto invalid = [&] { return KernelError("invalid projection " + ex_.name_to_string(sname) + "." + std::to_string(idx)); };
  if (x_.kind(I) != ExprKind::Const || x_.const_name(I) != sname) throw invalid();
  const Decl* S = find_decl(sname);
  if (!S || S->kind != DeclKind::Induct || S->ctors.size() != 1 ||
      args.size() != S->num_params + S->num_indices)
    throw invalid();
  const Decl* mk = find_decl(S->ctors[0]);
  // As in infer_const: S.mk must come before. While a block's constructors
  // are checked, its types are admitted and its constructors are not.
  if (!mk || (!infer_only && !admitted(*mk))) throw invalid();

  Idx r = x_.instantiate_lparams(type_of(*mk), mk->lparams, x_.const_levels(I), lv_);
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
