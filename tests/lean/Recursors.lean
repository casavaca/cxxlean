-- Inductive types whose recursors recursor_test.cpp checks: export.sh
-- exports them with Lean's own recursors, and cxxlean must generate the same.
-- No numerals, so that this test does not depend on literals
-- (literal_test.cpp tests those).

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

-- Iota (whnf.cpp, reduce_recursor): each `rfl` holds only if the kernel
-- computes the recursor.

-- double 2 = 4: the rules of MyNat.rec, applied twice.
noncomputable def double (n : MyNat) : MyNat :=
  MyNat.rec (motive := fun _ => MyNat) MyNat.zero (fun _ ih => MyNat.succ (MyNat.succ ih)) n
theorem double_two :
    double (.succ (.succ .zero)) = .succ (.succ (.succ (.succ .zero))) := rfl

-- 1 + 1 = 2: the motive is a function type, so the recursor takes an extra
-- argument after its major premise.
noncomputable def add (n : MyNat) : MyNat → MyNat :=
  MyNat.rec (motive := fun _ => MyNat → MyNat) (fun m => m) (fun _ ih m => MyNat.succ (ih m)) n
theorem one_add_one : add (.succ .zero) (.succ .zero) = .succ (.succ .zero) := rfl

-- K: h is a variable, yet MyEq.rec computes, since h can only be refl.
theorem by_K (a : MyNat) (h : MyEq a a) (m : MyNat) :
    (MyEq.rec (motive := fun _ _ => MyNat) m h : MyNat) = m := rfl

-- Structure eta: p is a variable, yet MyProd.rec computes, on ⟨p.1, p.2⟩.
structure MyProd (α β : Type) where
  fst : α
  snd : β
theorem by_eta (p : MyProd MyNat MyNat) (f : MyNat → MyNat → MyNat) :
    (MyProd.rec (motive := fun _ => MyNat) f p : MyNat) = f p.1 p.2 := rfl

-- Mutual: Tree.rec calls Forest.rec on the forest under a node.
noncomputable def size (t : Tree) : MyNat :=
  Tree.rec (motive_1 := fun _ => MyNat) (motive_2 := fun _ => MyNat)
    (fun _ n => MyNat.succ n) MyNat.zero (fun _ _ a b => add a b) t
theorem size_node : size (.node (.cons (.node .nil) .nil)) = .succ (.succ .zero) := rfl

-- A function field: the IH is a function too.
noncomputable def leftmost (t : Inf) : MyNat :=
  Inf.rec (motive := fun _ => MyNat) MyNat.zero (fun _ ih => MyNat.succ (ih .zero)) t
theorem leftmost_two : leftmost (.node fun _ => .node fun _ => .leaf) = .succ (.succ .zero) := rfl

-- One field, a MyNat. recursor_test forges its field type into one that
-- projects a Wrap (Lean itself cannot write that): Wrap.mk may not use itself.
inductive Wrap : Type
  | mk : MyNat → Wrap
