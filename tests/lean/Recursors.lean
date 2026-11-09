-- Inductive types whose recursors recursor_test.cpp checks: export.sh
-- exports them with Lean's own recursors, and cxxlean must generate the same.
-- No numerals: literals come with M3.

inductive MyNat : Type                     -- large elimination, rules
  | zero : MyNat
  | succ : MyNat → MyNat

inductive MyList (α : Type u) : Type u     -- a parameter, a universe
  | nil : MyList α
  | cons : α → MyList α → MyList α

inductive Vec (α : Type) : Nat → Type      -- an inductive family
  | nil : Vec α Nat.zero
  | cons : α → Vec α n → Vec α (Nat.succ n)

inductive MyEq {α : Sort u} (a : α) : α → Prop   -- K, large elimination
  | refl : MyEq a a

inductive MyFalse : Prop                   -- no constructor: any Sort

inductive MyOr (a b : Prop) : Prop         -- two constructors: Prop only
  | inl (h : a) : MyOr a b
  | inr (h : b) : MyOr a b

structure MyAnd (a b : Prop) : Prop where  -- fields are proofs: any Sort
  left : a
  right : b

inductive MyExists {α : Sort u} (p : α → Prop) : Prop   -- data: Prop only
  | intro (w : α) (h : p w) : MyExists p

inductive Box2 : Nat → Nat → Prop          -- data in the type: any Sort
  | mk (n : Nat) : Box2 Nat.zero n

inductive B3 : Nat → Prop                  -- only n+1 in the type: Prop only
  | mk (n : Nat) : B3 (Nat.succ n)

mutual                                     -- mutual, in Prop
inductive Ev : Nat → Prop
  | zero : Ev Nat.zero
  | succ : Od n → Ev (Nat.succ n)
inductive Od : Nat → Prop
  | succ : Ev n → Od (Nat.succ n)
end

mutual                                     -- mutual, in Type
inductive Tree : Type
  | node : Forest → Tree
inductive Forest : Type
  | nil : Forest
  | cons : Tree → Forest → Forest
end

inductive Inf : Type                       -- a field that is a function
  | leaf : Inf
  | node : (Nat → Inf) → Inf

inductive MyAcc {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : (y : α) → r y x → MyAcc r y) : MyAcc r x

class Out (α : Type) (β : outParam Type) where   -- outParam is dropped
  out : α → β
