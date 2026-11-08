// Unit tests for level normalization and equivalence.
#include <cstdio>
#include <cstdlib>

#include "../src/level.hpp"

using namespace cxxlean;

namespace {

int failures = 0;

void check(bool ok, const char* what) {
  if (!ok) {
    std::printf("FAIL: %s\n", what);
    ++failures;
  }
}

}  // namespace

int main() {
  Export ex;
  ex.levels.push_back(LevelNode{});  // id 0 is zero
  Levels lv(ex);

  // Parameters only need distinct name ids here; the name table is not used.
  auto param = [&](Idx name) {
    ex.levels.push_back(LevelNode{LevelKind::Param, name});
    return static_cast<Idx>(ex.levels.size() - 1);
  };
  const Idx u = param(1), v = param(2), w = param(3);
  auto num = [&](uint32_t k) { return lv.succ(Levels::zero(), k); };
  auto plus = [&](Idx l, uint32_t k) { return lv.succ(l, k); };
  auto max = [&](Idx a, Idx b) { return lv.max(a, b); };
  auto imax = [&](Idx a, Idx b) { return lv.imax(a, b); };
  auto eq = [&](Idx a, Idx b) { return lv.is_equivalent(a, b); };

  // Equal levels.
  check(eq(plus(u, 1), plus(u, 1)), "u+1 built twice: same tree, different nodes");
  check(eq(max(num(1), num(1)), num(1)), "max 1 1 = 1");
  check(eq(max(num(2), num(3)), num(3)), "max 2 3 = 3");
  check(eq(max(u, u), u), "max u u = u");
  check(eq(max(Levels::zero(), u), u), "max 0 u = u");
  check(eq(max(u, v), max(v, u)), "max u v = max v u");
  check(eq(max(u, max(v, w)), max(max(w, v), u)), "max u (max v w) = max (max w v) u");
  check(eq(max(plus(u, 1), u), plus(u, 1)), "max (u+1) u = u+1");
  check(eq(max(num(1), plus(u, 1)), plus(u, 1)), "max 1 (u+1) = u+1");
  check(eq(max(num(2), plus(u, 1)), max(plus(u, 1), num(2))), "max 2 (u+1) = max (u+1) 2");
  check(eq(plus(max(u, v), 1), max(plus(u, 1), plus(v, 1))), "(max u v)+1 = max (u+1) (v+1)");
  check(eq(imax(u, Levels::zero()), Levels::zero()), "imax u 0 = 0");
  check(eq(imax(Levels::zero(), u), u), "imax 0 u = u");
  check(eq(imax(num(1), u), u), "imax 1 u = u");
  check(eq(imax(u, u), u), "imax u u = u");
  check(eq(imax(u, plus(v, 1)), max(u, plus(v, 1))), "imax u (v+1) = max u (v+1)");
  check(eq(max(num(1), imax(u, plus(v, 1))), max(plus(v, 1), u)), "max 1 (imax u (v+1)) = max (v+1) u");
  check(eq(imax(max(u, plus(w, 1)), max(plus(u, 1), plus(v, 1))), max(plus(u, 1), max(plus(v, 1), plus(w, 1)))),
        "imax (max u (w+1)) (max (u+1) (v+1)) = max (u+1) (max (v+1) (w+1)): the official kernel misses this");
  check(eq(plus(imax(u, plus(v, 1)), 1), max(plus(u, 1), plus(v, 2))), "(imax u (v+1))+1 = max (u+1) (v+2)");

  // Different levels.
  check(!eq(u, v), "u ≠ v");
  check(!eq(u, plus(u, 1)), "u ≠ u+1");
  check(!eq(num(1), num(2)), "1 ≠ 2");
  check(!eq(max(u, v), u), "max u v ≠ u");
  check(!eq(imax(u, v), max(u, v)), "imax u v ≠ max u v: they differ when v = 0");
  check(!eq(max(num(2), plus(u, 1)), plus(u, 1)), "max 2 (u+1) ≠ u+1: they differ when u = 0");

  if (failures) return EXIT_FAILURE;
  std::printf("level_test: all passed\n");
  return EXIT_SUCCESS;
}
