# How cxxlean is tested

The arena publishes the results. This page is about the method: how
cxxlean is checked before it gets there. A checker is only as good as
the evidence that it rejects what is wrong and accepts what is right.

## Unit tests

`ctest --test-dir build` runs one test program per part of the kernel:
expressions (instantiate, abstract, compaction), type inference and def
eq, universe levels, inductive types, recursors, Quot, literals, nested
inductives, the eager mode of `decide`, structure eta in iota, and
unit-like types. Their inputs are written in Lean (`tests/lean/*.lean`,
exported by `tests/lean/export.sh`): cxxlean must generate exactly
Lean's own recursors for them, and each test also breaks the export (a
recursor with a rule too few, a constructor with a field too many, ...)
and expects a rejection.

## The arena's tests

```sh
tools/run_tests.py arena-tests
```

The arena's test package (`lean-arena-tests.tar.gz` from its site): the
tutorial, known bugs in other checkers and in the official kernel, and
tests made to be slow. Every verdict must be right.

The package leaves out the corner cases on which either answer counts,
because algorithmic and declarative def eq differ there. The arena's
repository builds them with `lka.py build-test`, and the real libraries
too, from Init to Mathlib. Each corner case must get an answer
without a crash, and each library must be accepted.

## Comparing with the official kernel

When cxxlean is slow on a declaration, the question is whether it does
more work than the official kernel or the same work more slowly. Both
kernels can count the definitions they unfold:

```sh
SMOKE_ONLY=name build/infer_smoke FILE.ndjson   # cxxlean
lean tools/kernel_unfolds.lean                  # official, for a Lean file
lean --run tools/replay_unfolds.lean FILE NAME  # official, for an export
```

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
* **Caches follow compaction.** After each compaction, every node a cache
  names, in a key or an answer, is read, so a stale one stops the program.
* **Caches off.** `CXXLEAN_NO_CACHE=1` switches every cache off; no verdict
  may change.
* **Admitted declarations.** The terms of a declaration reach infer only
  once it is admitted (design.md Q1); `type_of` and the others check
  that it is.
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
| infer_proj reads the type of S.mk before S.mk is admitted | the admitted check, at once, in `recursor_test` (the normal build accepts the forged Wrap) |
| relocation leaves the whnf cache out | poisoned read after a compaction, at once, on Init.Prelude |
| one infer cache shared by checking and inferring | nothing in the arena's bad tests |

The last one is a blind spot of the tests, not of the check: no bad test
first infers a term without checks and then checks it. `typecheck_test`
now has such a case (`id P P`) and fails on the planted bug.

The arena's package must run clean in the test build, with caches on and
off.
