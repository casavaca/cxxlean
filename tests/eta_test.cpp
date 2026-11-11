// Unit test for structure eta on a recursor's major premise
// (inductive_reduce_rec and to_cnstr_when_structure in whnf.cpp).
//
// The input is Lean's own output: tests/lean/EtaMajor.lean, exported to
// tests/lean/eta_major.ndjson by tests/lean/export.sh. Each theorem holds by
// iota on a structure: Prod.rec on a pair that has no whnf, And.rec on a
// variable proof, and And.rec on a proof with no whnf. Eta must come before
// computing the major premise (or the check never ends), and And, which
// eliminates into any Sort, gets eta although it is a proposition.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: eta_test tests/lean/eta_major.ndjson\n");
    return 1;
  }
  path = argv[1];

  const Outcome ok = check_all([](Export&) {});
  check(ok.error.empty(), "no error: got \"" + ok.error + "\"");
  for (const char* t : {"prodMajorNoWhnf", "andMajorEta", "andMajorNoWhnf"})
    check(ok.checked(t), std::string(t) + " is checked, not declined");

  // prodConst loopPair = 0 is false, and saying so must not need loopPair
  // either: rejected, at once.
  rejected("prodConst loopPair = Nat.zero", "does not match", [](Export& ex) {
    Decl& d = decl(ex, "prodMajorNoWhnf");
    Exprs x(ex);
    for (const Decl& b : ex.decls)
      if (ex.name_to_string(b.name) == "Nat.zero") d.type = Unchecked(x.app(x.app_fn(d.type.as_written()), x.constant(b.name, {})));
  });

  if (failures == 0) std::printf("eta_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
