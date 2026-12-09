-- Unit-like types (is_unit_like in defeq.cpp), which unit_like_test.cpp
-- checks. Each theorem says two variables are equal, by rfl. Lean's own
-- kernel (4.35) takes only structures with no fields as unit-like, and so
-- does its elaborator, so the theorems are added unchecked
-- (debug.skipKernelTC). The last two are false: their types have more than
-- one element.
import Lean
open Lean Meta Elab Tactic

-- Closes an equality goal with `Eq.refl` of its right side, unchecked.
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

-- ①: a structure whose fields are proofs or of unit-like types.
structure Bar : Type where
  bar : True

structure Foo (A B : Type) where
  foo : B
  bar : Unit
  baz : True
  barf : A = B

-- A later field's type mentions an earlier field.
structure Dep where
  x : Unit
  h : x = x

-- ① and ② together: a field of function type.
structure Fn where
  f : Nat → Unit

structure BoolWrap where
  b : Bool

set_option debug.skipKernelTC true in
theorem bar_eq (p q : Bar) : p = q := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem foo_unit_eq (p q : Foo Nat Unit) : p = q := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem dep_eq (p q : Dep) : p = q := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem fn_eq (p q : Fn) : p = q := by unchecked_rfl

-- ②: a function type whose codomain is unit-like, also behind `id`.
set_option debug.skipKernelTC true in
theorem arrow_eq (α : Type) (p q : α → Nat → Unit) : p = q := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem id_arrow_eq (α : Type) (p q : id (α → id Unit)) : p = q := by unchecked_rfl

-- False: foo is a Nat.
set_option debug.skipKernelTC true in
theorem foo_nat_eq (p q : Foo Nat Nat) : p = q := by unchecked_rfl

-- False: true and false.
set_option debug.skipKernelTC true in
theorem bool_wrap_eq (p q : BoolWrap) : p = q := by unchecked_rfl
