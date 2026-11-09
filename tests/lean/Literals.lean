-- Literals that literal_test.cpp checks (literal.cpp). Small numbers only:
-- arithmetic on large ones needs GMP.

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
