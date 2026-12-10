-- Literals that literal_test.cpp checks (literal.cpp). Small numbers only:
-- arithmetic on large ones needs GMP.
import Lean
open Lean Meta Elab Tactic

-- Closes an equality goal with `Eq.refl` of its right side, unchecked.
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

-- iota on a literal: Nat.casesOn 5 sees Nat.succ 4.
def isZero : Nat → Bool
  | 0 => true
  | _ => false
theorem isZero_five : isZero 5 = false := rfl
theorem isZero_zero : isZero 0 = true := rfl

-- def eq: 5 ≡ succ 4, 0 ≡ Nat.zero, and Nat.succ 4 computes to 5.
theorem five_succ : (5 : Nat) = Nat.succ 4 := rfl
theorem zero_zero : (0 : Nat) = Nat.zero := rfl
theorem succ_four : Nat.succ 4 = 5 := rfl

-- Small arithmetic, by unfolding Nat.add on literals one layer at a time.
theorem two_add_three : 2 + 3 = 5 := rfl

-- A string literal is String.ofList of its characters.
theorem ab : "ab" = String.ofList ['a', 'b'] := rfl

-- A shift or a power by more than 64 bits, where the answer needs no
-- computing: 0 << b = 0, 0 ^ b = 0 (b > 0), 1 ^ b = 1. From the arena's
-- bugs/nat-shift-huge. Lean's own kernel does not compute these powers (it
-- would unfold Nat.pow 2^64 times), so they are added unchecked.
theorem shiftLeft_zero_huge : Nat.shiftLeft 0 18446744073709551616 = 0 := rfl
set_option debug.skipKernelTC true in
theorem pow_zero_huge : Nat.pow 0 18446744073709551616 = 0 := by unchecked_rfl
set_option debug.skipKernelTC true in
theorem pow_one_huge : Nat.pow 1 18446744073709551616 = 1 := by unchecked_rfl
