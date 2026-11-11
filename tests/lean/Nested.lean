-- Nested inductive types that nested_test.cpp checks (inductive.cpp,
-- section 9): Lean's own recursors for them must be what the kernel
-- generates from the block and its auxiliary members.

-- One auxiliary member, List Tree: recursors Tree.rec and Tree.rec_1.
inductive Tree where
  | node : List Tree → Tree

-- Nested in nested: List (Option T), then Option T inside List's cons.
inductive T where
  | node : List (Option T) → T

-- The same nested occurrence twice: one auxiliary member for List U.
inductive U where
  | a : List U → U
  | b : List U → Option U → U

-- With a parameter: the auxiliary member is List (Rose α).
inductive Rose (α : Type) where
  | node : α → List (Rose α) → Rose α

-- Nested in a structure: Prod P Nat.
inductive P where
  | mk : List (P × Nat) → P

-- Nested through a type whose constructor holds a nested type at a max
-- level, as Cedar's `Value` does with its `Map Attr Value`: MyMap.mk holds a
-- `List.{max u v} (α × β)`. Put in u = v = 0, the official kernel writes the
-- level `0`, and the recursor must say `List.{0}` too, not `List.{max 0 0}`.
inductive MyMap (α : Type u) (β : Type v) where
  | mk : List (α × β) → MyMap α β
inductive Value where
  | prim : Nat → Value
  | record : MyMap String Value → Value

-- An auxiliary member whose type mentions the block: Foo W f gives the
-- member Foo W, of type (W → Nat) → Type. So its type is checked after the
-- constructors, where W is admitted.
inductive Foo (α : Type) : (α → Nat) → Type where
  | mk (f : α → Nat) : Foo α f
inductive W where
  | leaf : W
  | node : Foo W (fun _ => 0) → W

-- Iota through Tree.rec_1: the IH of node is Tree.rec_1 on the list.
noncomputable def Tree.size (t : Tree) : Nat :=
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ n => n + 1) 0 (fun _ _ a b => a + b) t
theorem size_three : Tree.size (.node [.node [], .node []]) = 3 := rfl
theorem size_one : Tree.size (.node []) = 1 := rfl
