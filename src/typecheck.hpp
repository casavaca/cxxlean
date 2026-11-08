// Type inference: given a term, compute its type.
//
// For now `infer` runs in what the official kernel calls `infer_only` mode:
// it computes the type the term would have if it were well typed, but does
// not check that it is. For an application `f a` it reads the result type off
// the type of `f` and never compares the type of `a` with the domain; that
// comparison needs definitional equality, which comes next.
//
// Each rule is the typing rule of the same name:
//
//   Sort    Sort u : Sort (u+1)
//   Const   c.{us} : (type of c) with its universe parameters set to us
//   FVar    x : A, as recorded when x was made
//   App     f : (x : A) → B  gives  f a : B[x := a]
//   Lam     b : B under x : A  gives  (fun x : A => b) : (x : A) → B
//   Pi      A : Sort u, and B : Sort v under x : A,
//           give  ((x : A) → B) : Sort (imax u v)
//   Proj    p : S params  gives  p.i : (type of field i of S.mk), with the
//           parameters put in and earlier fields read off p (see infer_proj)
#pragma once

#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>

#include "expr.hpp"
#include "level.hpp"

namespace cxxlean {

// The input is ill-typed: the verdict is Reject.
struct KernelError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

// The input needs something the checker cannot do yet: the verdict is Decline.
struct NotImplemented : std::runtime_error {
  using std::runtime_error::runtime_error;
};

class TypeChecker {
 public:
  explicit TypeChecker(Export& ex) : ex_(ex), lv_(ex), x_(ex) {}

  // The type of `e`, which must be closed (free variables are fine).
  Idx infer(Idx e);

  // `e` computed at its head until no rule applies (weak head normal form).
  // See whnf.cpp.
  Idx whnf(Idx e);

  // Definitional equality: do `t` and `s` compute to the same thing? Both
  // must be closed. See defeq.cpp.
  bool is_def_eq(Idx t, Idx s);

  Exprs& exprs() { return x_; }
  Levels& levels() { return lv_; }

 private:
  // The declaration with this name, or nullptr.
  const Decl* find_decl(Idx name) const {
    auto it = ex_.decl_by_name.find(name);
    return it == ex_.decl_by_name.end() ? nullptr : &ex_.decls[it->second];
  }
  // An inductive type with one constructor, no indices, and no recursive
  // field: a structure such as `Prod` or `Unit`.
  static bool is_non_rec_structure(const Decl& d) {
    return d.kind == DeclKind::Induct && d.ctors.size() == 1 && d.num_indices == 0 && !d.is_rec;
  }
  // `type : Prop`. `type` must be a type.
  bool is_prop(Idx type);

  Idx infer_const(Idx e);
  Idx infer_app(Idx e);
  Idx infer_lambda(Idx e);
  Idx infer_pi(Idx e);
  Idx infer_proj(Idx e);

  // The level `u` of a type that must be a Sort, and the Pi node of a type
  // that must be a function type. Both are the official kernel's names. `t`
  // may only reduce to that shape, as `T` does after `def T := Type`, so
  // they put `t` in whnf first.
  Idx ensure_sort(Idx t);
  Idx ensure_pi(Idx t);

  // whnf.cpp. With cheap_proj, whnf_core reduces the structure under a
  // projection with whnf_core instead of whnf, so without unfolding
  // definitions; def eq uses that to stay lazy.
  Idx whnf_core(Idx e, bool cheap_proj = false);
  Idx reduce_proj(Idx e, bool cheap_proj);
  Idx reduce_proj_core(Idx c, Idx sname, uint32_t idx);
  const Decl* is_delta(Idx e) const;
  Idx unfold_definition(Idx e);
  void decline_if_stuck(Idx e) const;

  // defeq.cpp. LBool is a yes / no / "this test cannot tell".
  enum class LBool : uint8_t { False, True, Undef };
  enum class Step : uint8_t { Continue, Unknown, Equal, Different };
  bool is_def_eq_core(Idx t, Idx s);
  LBool quick_is_def_eq(Idx t, Idx s);
  bool is_def_eq_binding(Idx t, Idx s);
  bool is_def_eq_levels(Idx t_fn, Idx s_fn);
  bool is_def_eq_args(Idx t, Idx s);
  bool is_def_eq_app(Idx t, Idx s);
  LBool is_def_eq_proof_irrel(Idx t, Idx s);
  bool try_eta_expansion_core(Idx t, Idx s);
  bool try_eta_expansion(Idx t, Idx s) { return try_eta_expansion_core(t, s) || try_eta_expansion_core(s, t); }
  bool try_eta_struct_core(Idx t, Idx s);
  bool try_eta_struct(Idx t, Idx s) { return try_eta_struct_core(t, s) || try_eta_struct_core(s, t); }
  bool is_def_eq_unit_like(Idx t, Idx s);
  LBool lazy_delta_reduction(Idx& t, Idx& s);
  Step lazy_delta_reduction_step(Idx& t, Idx& s);
  Idx try_unfold_proj_app(Idx e);
  bool lazy_delta_proj_reduction(Idx& t, Idx& s, Idx sname, uint32_t idx);

  Export& ex_;
  Levels lv_;
  Exprs x_;
  // A node always has the same type, so each one is inferred once. This holds
  // with free variables too: an FVar's type never changes after it is made.
  std::unordered_map<Idx, Idx> infer_cache_;
  // Likewise a node always has the same whnf.
  std::unordered_map<Idx, Idx> whnf_cache_;
  // Pairs (t, s) already found equal, and pairs whose arguments were found
  // not equal in lazy_delta_reduction_step. Key: see pair_key in defeq.cpp.
  std::unordered_set<uint64_t> eqv_success_, eqv_failure_;
};

}  // namespace cxxlean
