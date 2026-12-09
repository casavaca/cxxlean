// Unit test for unit-like types (is_unit_like in defeq.cpp).
//
// The input is Lean's own output: tests/lean/UnitLike.lean, exported by
// tests/lean/export.sh to three files. unit_like.ndjson has the theorems
// that hold, each `p = q` for two variables of a unit-like type: structures
// whose fields are proofs or unit-like, and function types into Unit. The
// other two files have one false theorem each, `p = q` for two variables of
// a type with more than one element; they must be rejected.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: unit_like_test tests/lean\n");
    return 1;
  }
  const std::string dir = argv[1];

  const std::string good = dir + "/unit_like.ndjson";
  path = good.c_str();
  const Outcome ok = check_all([](Export&) {});
  check(ok.error.empty(), "no error: got \"" + ok.error + "\"");
  for (const char* t : {"bar_eq", "foo_unit_eq", "dep_eq", "fn_eq", "arrow_eq", "id_arrow_eq"})
    check(ok.checked(t), std::string(t) + " is checked, not declined");

  // Foo Nat Nat: the field foo is a Nat, so p and q may differ.
  const std::string foo_nat = dir + "/unit_like_foo_nat.ndjson";
  path = foo_nat.c_str();
  rejected("Foo Nat Nat is not unit-like", "does not match", [](Export&) {});

  // BoolWrap: the field b is a Bool.
  const std::string bool_wrap = dir + "/unit_like_bool_wrap.ndjson";
  path = bool_wrap.c_str();
  rejected("BoolWrap is not unit-like", "does not match", [](Export&) {});

  if (failures == 0) std::printf("unit_like_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
