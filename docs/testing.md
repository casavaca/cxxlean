# How cxxlean is tested

A checker is only as good as the evidence that it rejects what is wrong
and accepts what is right. Here is the evidence, and how to reproduce it.

## Unit tests

`ctest --test-dir build` runs one test program per part of the kernel:
expressions (instantiate, abstract, compaction), type inference and def
eq, universe levels, inductive types, recursors, Quot, literals, nested
inductives, and the eager mode of `decide`. The inductive tests are
written in Lean (`tests/lean/*.lean`, exported by `tests/lean/export.sh`):
cxxlean must generate, for `Nat`, `List`, `Vec`, `Eq`, mutual and nested
types, exactly Lean's own recursors, and each test also breaks the export
(a recursor with a rule too few, a constructor with a field too many, ...)
and expects a rejection.

## The arena's test package

```sh
tools/run_tests.py arena-tests
```

208 tests (the package of 10 November 2026): the tutorial, known bugs in
other checkers (and in the official kernel), corner cases, and tests made
to be slow. cxxlean gives 208 correct answers, none wrong, with a 300 s
limit per test.

The package leaves out the corner cases on which either answer counts,
because algorithmic and declarative def eq differ there (30 of them).
Built with `lka.py build-test`, they run without a crash: cxxlean answers
28 at once. On the other two it runs until the time limit, as the official
kernel does, in a constant 8 MB (`eta-struct-major-no-whnf` and
`eta-struct-major-and-no-whnf`: the major premise of a recursor has no
whnf, and both kernels compute it before trying structure eta).

## Real libraries

The arena's real-library tests, built with its `lka.py build-test`, and
Mathlib at the arena's pin (Lean 4.34.1, rev d13f23b). cxxlean's column
was measured locally on 10 November 2026: wall clock on one core of a
shared machine, one run each (the same binary varied by 10 to 20% between
busy and quiet hours). The official kernel's and kefir's columns are the
arena's own published results, from its CI runners, so the columns are
not exactly comparable. cxxlean's column will be replaced by the arena's
once cxxlean has run there.

| library | cxxlean | official | kefir |
|---|---|---|---|
| Init | 15 s · 0.18 GiB | 44 s · 0.6 GiB | 16 s · 0.2 GiB |
| Std | 27 s · 0.33 GiB | 79 s · 0.9 GiB | 30 s · 0.3 GiB |
| reachability | 13 s · 0.37 GiB | 20 s · 1.6 GiB | 4 s · 0.3 GiB |
| con-leche | 31 s · 0.36 GiB | 70 s · 0.8 GiB | 38 s · 0.3 GiB |
| Cedar | 34 s · 0.42 GiB | 95 s · 1.3 GiB | 44 s · 0.4 GiB |
| navier-stokes-euler | 249 s · 0.66 GiB | 690 s · 2.5 GiB | 121 s · 0.6 GiB |
| cslib | 150 s · 1.10 GiB | 506 s · 3.4 GiB | 119 s · 1.0 GiB |
| Mathlib | 803 s · 3.44 GiB | 2610 s · 9.9 GiB | 315 s · 2.3 GiB |

All are accepted, every declaration checked (Mathlib: 718,577).

This found two bugs, both on good exports that cxxlean got wrong, and
neither unsound:

* **Cedar was rejected.** Its `Value` type is nested through a map whose
  constructor holds a `List.{max u v}`. Building the auxiliary members
  puts in u = v = 0; the official kernel then writes the level `0`, while
  cxxlean wrote `max 0 0`. Equal levels, but recursors are compared node
  by node. Level instantiation now simplifies as the official one does,
  and `tests/lean/Nested.lean` has the smallest case.
* **reachability took 28 minutes** (the official kernel: 20 s). Collection
  dropped a cache entry as soon as its value was garbage, though its key
  was still in use, so a breadth-first search computed the same whnf again
  after every collection. A kept key now keeps its value.

## Comparing with the official kernel

When cxxlean is slow on a declaration, the question is whether it does
more work than the official kernel or the same work more slowly. Both
kernels can count the definitions they unfold:

```sh
SMOKE_ONLY=name build/infer_smoke FILE.ndjson   # cxxlean
lean tools/kernel_unfolds.lean                  # official, for a Lean file
lean --run tools/replay_unfolds.lean FILE NAME  # official, for an export
```

This found the missing eager mode (four `grind` proofs in Init: 238,000
unfolds against the official 6,716) and the reachability bug above
(every definition unfolded 20 to 26 times as often).

## The test build

```sh
tools/poison_test.sh
```

Some mistakes would be silent: the checker would check the wrong term and
give an answer. A separate build makes them stop the program instead. Its
checks compile away in the normal build.

* **Poisoned nodes.** Collection reuses the indices of dropped nodes,
  which is correct only while nothing still holds a dropped index. In the
  test build a dropped node stays in the table, marked dead, and every
  read of the table checks for it. Regions collect every few hundred
  nodes, so small tests collect too.
* **Sanitizers.** AddressSanitizer and UBSan, to catch a reference into a
  table held across a push that grows the table.
* **Shortcuts against their definitions.** Putting n values in at once
  must give the same result as putting them in one at a time;
  instantiate_rev must undo abstract; the values put in must be closed;
  setting universe parameters while skipping the terms that have none must
  give what walking every node gives.
* **Reference tables.** Each of the checker's own hash tables (the caches,
  the hash-consing index, and compaction's map from old to new indices)
  keeps a `std::unordered_map` beside it, and every lookup, insertion and
  deletion is checked against that map.
* **Caches off.** `CXXLEAN_NO_CACHE=1` switches every cache off; no verdict
  may change.
* **Lasting caches.** The fingerprint caches live across declarations, so
  they refuse a node made during one (in every build).

Each check was tested by planting the bug it is meant to catch:

| planted bug | caught by |
|---|---|
| whnf's loop collects with no roots | poisoned read, at once (the normal build rejects the good Init.Prelude, "loose bound variable #1") |
| instantiate_rev puts the values in the wrong order | the shortcut check, at once |
| deletion from the hash-consing index leaves a node unreachable (Algorithm R's `>=` as `>`) | the reference tables, at once |
| a cache loses an entry when it grows | the reference tables, at once |
| compaction's relocation off by one past the first 64 nodes | the reference tables, at once |
| the has-param flag leaves out a Const's first level | the shortcut check, at once (the normal build rejects the good Init.Prelude, at `Unit.unit`) |
| one infer cache shared by checking and inferring | nothing in the arena's 80 bad tests |

The last one is a blind spot of the tests, not of the check: no bad test
first infers a term without checks and then checks it. `typecheck_test`
now has such a case (`id P P`) and fails on the planted bug.

In the test build, the arena package runs clean, with caches on and off.
