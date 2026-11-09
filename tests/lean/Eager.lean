-- eagerReduce (TypeChecker::eager_reduce_), the way grind's arithmetic
-- proofs use it (eagerReflBoolTrue): `eagerReduce (α := true = true)
-- (Eq.refl true)` stands for a proof that some computation gives true, and
-- the kernel checks that against the type expected, in eager mode. Here the computation, Nat.beq x 1000000, has a free
-- variable (the let variable x): only in eager mode does the kernel compute
-- it with GMP at once, instead of unfolding Nat.beq a million times.
theorem under_let : True :=
  let x := 1000000
  (fun (_ : Nat.beq x 1000000 = true) => trivial) (eagerReduce (α := true = true) (Eq.refl true))

-- The same fact with no free variable: computed without eager mode.
theorem closed : Nat.beq 1000000 1000000 = true := Eq.refl true
