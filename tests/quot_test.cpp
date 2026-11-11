// Unit tests for quotient types (quot.cpp): the four built-in constants and
// the two rules of Quot.lift and Quot.ind.
//
// The input is Lean's own output: tests/lean/Quot.lean, exported to
// tests/lean/quot.ndjson by tests/lean/export.sh. It must be accepted; each
// spoiled copy must be rejected.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: quot_test tests/lean/quot.ndjson\n");
    return 1;
  }
  path = argv[1];

  // Lean's Quot, and theorems that hold only by Quot.lift's rule
  // (isOdd_three, isOdd_two) or that use Quot.ind (flipP_flipP).
  const std::string ok = verdict([](Export&) {});
  check(ok.empty(), "Lean's Quot is accepted: got \"" + ok + "\"");

  // --- the four types -----------------------------------------------------------
  // Quot.lift without its proof:
  //   {α} {r} {β} (f : α → β) → Quot r → β
  // would let `unwrap := Quot.lift id` prove 1 = 3 from Quot.sound.
  rejected("Quot.lift without its proof", "its type differs from the kernel's own", [](Export& ex) {
    Exprs x(ex);
    Decl& lift = decl(ex, "Quot.lift");
    // Π α, Π r, Π β, Π f, Π (h : …), Π (q : Quot r), β: drop the Π h. Its
    // body does not use h, so instantiate (with anything closed) removes the
    // binder and lowers the variables bound outside it.
    std::vector<Idx> pis;
    Idx t = lift.type.as_written();
    for (int i = 0; i < 5; ++i) pis.push_back(t), t = x.binding_body(t);
    Idx body = x.instantiate(t, x.sort(Levels::zero()));
    for (int i = 3; i >= 0; --i) {
      const auto [domain, b, info] = x.binder_of(pis[i]);
      body = x.binder(ExprKind::Pi, domain, body, info);
    }
    lift.type = Unchecked(body);
  });
  rejected("Quot.lift with Quot.ind's type", "its type differs from the kernel's own",
           [](Export& ex) { decl(ex, "Quot.lift").type = decl(ex, "Quot.ind").type; });
  rejected("Quot.mk with Quot's type", "its type differs from the kernel's own",
           [](Export& ex) { decl(ex, "Quot.mk").type = decl(ex, "Quot").type; });
  rejected("Quot.lift with one universe parameter", "universe parameter",
           [](Export& ex) { decl(ex, "Quot.lift").lparams.pop_back(); });
  rejected("Quot.mk declared as the lift", "must be named Quot.lift",
           [](Export& ex) { decl(ex, "Quot.mk").quot = QuotKind::Lift; });

  // Quot itself must be the built-in one: an axiom (or a def) of the same
  // type is not.
  rejected("Quot as an axiom", "needs the built-in Quot declared before it",
           [](Export& ex) { decl(ex, "Quot").kind = DeclKind::Axiom; });
  rejected("Quot.mk as an axiom", "needs the built-in Quot.mk declared before it",
           [](Export& ex) { decl(ex, "Quot.mk").kind = DeclKind::Axiom; });

  // --- the rule of Quot.lift ------------------------------------------------------
  // isOdd (mk 2) = false, proved by the proof of isOdd (mk 3) = true: the
  // kernel computes both sides with the rule and finds true ≠ false.
  rejected("isOdd 2 = false proved by isOdd 3 = true's proof", "does not match",
           [](Export& ex) { decl(ex, "isOdd_two").value = decl(ex, "isOdd_three").value; });

  if (failures == 0) std::printf("quot_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
