# Changelog

## Where it stands (10 November 2026)

* It checks lean4export files (format 3.1.x) by the rules of Lean 4.35's
  kernel: inductive types with their recursors, nested and mutual ones,
  Quot, Nat and String literals, eta, proof irrelevance and K.
  Arithmetic on literals uses GMP, for Lean's own Nat functions (4.34.1,
  4.35.0-rc4 and 4.35.0).
* Where the official kernel rejects something right, cxxlean may accept
  it: structure eta comes before the whnf of a recursor's major premise
  ([design.md](design.md) §16).
* Unsafe and partial declarations are declined. The rest of the limits
  are in the [README](../README.md).
* The arena's test package: every verdict right. Its corner cases where
  either answer counts all get an answer.
* Real libraries, from Init to Mathlib, are all accepted.

How it got here, and why: [design.md](design.md).

## Changes

In the order they happened, one line each, with a rough date:
"November 2026: we added / learned / decided ...". The commit messages
have the details.

* November 2026: we decided to check the arguments of `f a b c` in one
  walk down f's type, instead of one at a time as the official kernel
  does (design.md §17): 5 to 8% fewer cycles on Init, Std and cslib.
* November 2026: we gave the file's terms a type of their own, so that
  only check hands them to infer (design.md Q1). Fitting the code to it
  found an ill-typed constructor we had accepted, one that projects its
  own type.
* November 2026: names and declaration indices got types of their own
  too (design.md Q1); building needs C++23 now.
* December 2026: we took the wider unit-like rule from Lean's master
  kernel (lean4#15372): two variables of a structure whose fields are
  proofs or unit-like, or of a function type into one, are equal. Lean
  4.35 rejects `(p q : α → Unit) : p = q := rfl`; we accept it now.
* December 2026: Nat literals are kept as GMP numbers, not as the
  decimal digits the file writes. Converting them back and forth cost
  far more than the arithmetic: the arena's new gf3-matrix-product went
  from 494 s and 7.8 GiB to 4.2 s and 3.3 GiB ([design.md](design.md)
  §18).
* December 2026: we drew the tutorial. 50 figures (tools/figures.py)
  replace most of its text trees, traces and tables, and a new subsection
  covers structure eta and unit-like types in def eq.
