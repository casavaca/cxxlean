-- Structure eta on a recursor's major premise, which eta_test.cpp checks.
-- Adapted from the Lean Kernel Arena's corner-cases/eta-struct-major.lean
-- (Apache 2.0). Lean's own kernel (4.35) cannot check these theorems: it
-- computes the major premise first, which never ends here, and it does no
-- eta for propositions. So they are added unchecked (debug.skipKernelTC).
import Lean
open Lean Meta Elab Tactic

set_option linter.defProp false

-- Closes an equality goal with `Eq.refl` of its right side, unchecked.
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

-- A proof with no weak head normal form: Coquand's paradox, with propext.
theorem tautext {A B : Prop} (a : A) (b : B) : A = B := propext ⟨fun _ => b, fun _ => a⟩
def True' : Prop := ∀ A : Prop, A → A
def delta : True' → True' := fun z => z (True' → True') id z
def omega : True' := fun _ a => cast (tautext id a) delta
def Omega : True' := delta omega

-- A pair whose whnf never ends: an Acc.rec on that proof.
def loopAcc : Acc (fun _ _ : Nat => False) 0 := Omega _ (Acc.intro 0 fun _ h => h.elim)
noncomputable def loopPair : Nat × Nat :=
  Acc.rec (motive := fun _ _ => Nat × Nat) (fun _ _ _ => (0, 0)) loopAcc
noncomputable def prodConst (p : Nat × Nat) : Nat := Prod.rec (motive := fun _ => Nat) (fun _ _ => 1) p

-- Prod.rec on loopPair: eta first, and loopPair is never computed.
set_option debug.skipKernelTC true in
theorem prodMajorNoWhnf : prodConst loopPair = 1 := by unchecked_rfl

-- And eliminates into any Sort, so its proofs get eta too.
set_option debug.skipKernelTC true in
theorem andMajorEta (P Q : Prop) (A : Type) (f : P → Q → A) (x : P ∧ Q) :
    (And.rec f ⟨x.1, x.2⟩ : A) = And.rec f x := by unchecked_rfl

-- Both at once: an And proof with no whnf.
noncomputable def andConst (h : True ∧ True) : Nat := And.rec (motive := fun _ => Nat) (fun _ _ => 1) h
set_option debug.skipKernelTC true in
theorem andMajorNoWhnf : andConst (Omega _ ⟨.intro, .intro⟩) = 1 := by unchecked_rfl
