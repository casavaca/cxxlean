-- Quotient types that quot_test.cpp checks: export.sh exports them with
-- Lean's own Quot, Quot.mk, Quot.lift and Quot.ind. No numerals, so that
-- this test does not depend on literals (literal_test.cpp tests those).

inductive MyNat : Type
  | zero : MyNat
  | succ : MyNat → MyNat

def MyNat.odd : MyNat → Bool
  | zero => false
  | succ n => !n.odd

theorem not_not : ∀ b : Bool, (!!b) = b
  | true => rfl
  | false => rfl

-- Parity: the naturals with "same parity" glued together.
def sameParity (a b : MyNat) : Prop := a.odd = b.odd
def Parity := Quot sameParity

-- Quot.lift: isOdd gives related numbers the same answer, by definition.
def isOdd : Parity → Bool :=
  Quot.lift MyNat.odd (fun _ _ h => h)

-- Quot.lift f h (Quot.mk r a) ⇒ f a: only this rule makes `rfl` work.
theorem isOdd_three : isOdd (Quot.mk _ (.succ (.succ (.succ .zero)))) = true := rfl
theorem isOdd_two : isOdd (Quot.mk _ (.succ (.succ .zero))) = false := rfl

-- Lift into another quotient: flip parity.
def flipP : Parity → Parity :=
  Quot.lift (fun a => Quot.mk sameParity (.succ a))
    (fun a b (h : a.odd = b.odd) => Quot.sound (congrArg (fun x => !x) h))

-- Quot.ind: a property of every q follows from one of every Quot.mk a.
theorem flipP_flipP (q : Parity) : flipP (flipP q) = q :=
  Quot.ind (β := fun q => flipP (flipP q) = q)
    (fun a => Quot.sound (not_not a.odd)) q
