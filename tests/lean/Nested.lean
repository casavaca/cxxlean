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

-- Iota through Tree.rec_1: the IH of node is Tree.rec_1 on the list.
noncomputable def Tree.size (t : Tree) : Nat :=
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ n => n + 1) 0 (fun _ _ a b => a + b) t
theorem size_three : Tree.size (.node [.node [], .node []]) = 3 := rfl
theorem size_one : Tree.size (.node []) = 1 := rfl
