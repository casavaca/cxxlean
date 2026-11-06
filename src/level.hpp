// Building universe levels.
//
// A level is built from `zero`, `succ`, `max`, `imax` and parameters `u`.
// `imax u v` is `max u v`, except that it is `zero` when `v` is `zero`; it is
// the level of `(x : A) → B` with `A : Sort u` and `B : Sort v`, so that a
// function into a proposition is again a proposition.
//
// The checker only builds levels here and never simplifies them, so `succ`
// of `max u v` stays as written. Comparing levels comes with definitional
// equality.
#pragma once

#include <vector>

#include "export.hpp"

namespace cxxlean {

class Levels {
 public:
  // New levels go to the end of the export's level table, like new expressions.
  explicit Levels(Export& ex) : ex_(ex) {}

  static constexpr Idx zero() { return 0; }  // export id 0 is always zero
  Idx succ(Idx l);
  Idx max(Idx l, Idx r);
  Idx imax(Idx l, Idx r);

  // `l` with each parameter `ps[i]` replaced by `us[i]`. This gives a
  // universe-polymorphic constant its levels: `List.{u}` used as `List.{0}`.
  Idx instantiate(Idx l, const std::vector<Idx>& ps, const std::vector<Idx>& us);

 private:
  Idx push(LevelNode n);

  Export& ex_;
};

}  // namespace cxxlean
