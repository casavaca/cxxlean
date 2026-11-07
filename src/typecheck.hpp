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
#pragma once

#include <stdexcept>
#include <string>
#include <unordered_map>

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

  Exprs& exprs() { return x_; }
  Levels& levels() { return lv_; }

 private:
  Idx infer_const(Idx e);
  Idx infer_app(Idx e);
  Idx infer_lambda(Idx e);
  Idx infer_pi(Idx e);

  // The level `u` of a type that must be a Sort, and the Pi node of a type
  // that must be a function type. Both are the official kernel's names. `t`
  // may only reduce to that shape, as `T` does after `def T := Type`, so
  // they put `t` in whnf first.
  Idx ensure_sort(Idx t);
  Idx ensure_pi(Idx t);

  // whnf.cpp
  Idx whnf_core(Idx e);
  Idx unfold_definition(Idx e);

  Export& ex_;
  Levels lv_;
  Exprs x_;
  // A node always has the same type, so each one is inferred once. This holds
  // with free variables too: an FVar's type never changes after it is made.
  std::unordered_map<Idx, Idx> infer_cache_;
  // Likewise a node always has the same whnf.
  std::unordered_map<Idx, Idx> whnf_cache_;
};

}  // namespace cxxlean
