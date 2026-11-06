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

  Exprs& exprs() { return x_; }
  Levels& levels() { return lv_; }

 private:
  Idx infer_const(Idx e);
  Idx infer_app(Idx e);
  Idx infer_lambda(Idx e);
  Idx infer_pi(Idx e);

  // The level `u` of a type known to be `Sort u`, and the Pi node of a type
  // known to be a function type. Both are the official kernel's names. Once
  // whnf exists, they will reduce `t` first; until then `t` must already
  // have that shape.
  Idx ensure_sort(Idx t);
  Idx ensure_pi(Idx t);

  Export& ex_;
  Levels lv_;
  Exprs x_;
  // A node always has the same type, so each one is inferred once. This holds
  // with free variables too: an FVar's type never changes after it is made.
  std::unordered_map<Idx, Idx> infer_cache_;
};

}  // namespace cxxlean
