// Unit test for eager reduction (TypeChecker::eager_reduce_).
//
// The input is Lean's own output: tests/lean/Eager.lean, exported to
// tests/lean/eager.ndjson by tests/lean/export.sh. under_let holds by a
// computation with a free variable, which only eager mode does at once (with
// GMP); unfolded one layer at a time it would pass the step limit and
// decline. So both theorems must be checked, not declined.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: eager_test tests/lean/eager.ndjson\n");
    return 1;
  }
  path = argv[1];

  const std::string ok = verdict([](Export&) {});
  check(ok.empty(), "eagerReduce under a let variable is computed at once: got \"" + ok + "\"");

  // Nat.beq x 1000001 = true does not hold: the same proof must be rejected.
  // (Spoiled in the closed theorem, whose statement is a plain term.)
  rejected("Nat.beq 1000000 1000000 = false proved by Eq.refl true", "does not match", [](Export& ex) {
    Decl& d = decl(ex, "closed");
    // closed : @Eq Bool (Nat.beq 1000000 1000000) true; make the right side false.
    Exprs x(ex);
    for (const Decl& b : ex.decls)
      if (ex.name_to_string(b.name) == "Bool.false") d.type = Unchecked(x.app(x.app_fn(d.type.as_written()), x.constant(b.name, {})));
  });

  if (failures == 0) std::printf("eager_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
