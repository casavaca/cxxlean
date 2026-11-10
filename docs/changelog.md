# Changelog

## Where it stands (10 November 2026)

* It checks lean4export files (format 3.1.x) by the rules of Lean 4.35's
  kernel: inductive types with their recursors, nested and mutual ones,
  Quot, Nat and String literals, eta, proof irrelevance and K.
  Arithmetic on literals uses GMP, for Lean's own Nat functions (4.34.1,
  4.35.0-rc4 and 4.35.0).
* Where the official kernel rejects something right, cxxlean may accept
  it: structure eta comes before computing a recursor's major premise
  ([design.md](design.md) §16).
* Unsafe and partial declarations are declined. The rest of the limits
  are in the [README](../README.md).
* The arena's test package: 208 right answers out of 208. Its 30 corner
  cases where either answer counts all get an answer.
* Real libraries, from Init to Mathlib, are all accepted; Mathlib takes
  803 s and 3.44 GiB on one core ([testing.md](testing.md)).

How it got here, and why: [design.md](design.md).

## Changes

In the order they happened, one line each, with a rough date:
"November 2026: we added / learned / decided ...". The commit messages
have the details.

None yet.
