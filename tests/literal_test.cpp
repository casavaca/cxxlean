// Unit tests for literals (literal.cpp).
//
// The input is Lean's own output: tests/lean/Literals.lean, exported to
// tests/lean/literals.ndjson by tests/lean/export.sh. Its theorems hold only
// if the kernel reads 5 as Nat.succ 4 and "ab" as String.ofList ['a', 'b'].
// The library they pull in also has arithmetic on large numbers, which
// GMP computes. The test asks for no error, and for the theorems below to
// be checked, not declined.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: literal_test tests/lean/literals.ndjson\n");
    return 1;
  }
  path = argv[1];

  const Outcome ok = check_all([](Export&) {});
  check(ok.error.empty(), "no error: got \"" + ok.error + "\"");
  for (const char* t : {"isZero_five", "isZero_zero", "five_succ", "zero_zero", "succ_four", "two_add_three", "ab",
                        "shiftLeft_zero_huge", "pow_zero_huge", "pow_one_huge"})
    check(ok.checked(t), std::string(t) + " is checked, not declined");

  // isZero 5 = true, proved by isZero 0 = true's proof: iota on 5 must take
  // the succ branch.
  rejected("isZero 5 = false proved by isZero 0 = true's proof", "does not match",
           [](Export& ex) { decl(ex, "isZero_five").value = decl(ex, "isZero_zero").value; });
  // 2 + 3 = 5 proved by Nat.succ 4 = 5's proof: fine, both sides are 5.
  check(check_all([](Export& ex) { decl(ex, "two_add_three").value = decl(ex, "succ_four").value; }).error.empty(),
        "2 + 3 = 5 proved by Nat.succ 4 = 5's proof: both are 5");

  // 0 ^ 2^64 = 0 proved by 1 ^ 2^64 = 1's proof, Eq.refl 1: 0 ^ 2^64 must
  // compute to 0, not 1 (the rule 0 ^ 0 = 1 is for b = 0 only).
  rejected("0 ^ 2^64 = 0 proved by 1 ^ 2^64 = 1's proof", "does not match",
           [](Export& ex) { decl(ex, "pow_zero_huge").value = decl(ex, "pow_one_huge").value; });

  // A Nat whose succ is not named Nat.succ is not the Nat literals are made
  // of: the literals decline, and nothing is wrongly accepted or rejected.
  const Outcome odd = check_all([](Export& ex) {
    for (std::string& s : ex.strings)
      if (s == "succ") s = "suc";
  });
  check(odd.error.empty(), "an odd Nat: no error: got \"" + odd.error + "\"");
  check(!odd.checked("isZero_five"), "an odd Nat: isZero 5 declines");

  if (failures == 0) std::printf("literal_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
