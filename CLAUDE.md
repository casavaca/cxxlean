# CLAUDE.md

Instructions for AI agents (and people) working on cxxlean, a Lean 4
kernel checker for the [Lean Kernel Arena](https://arena.lean-lang.org/).  
Put personal preferences, such as the style of replies or learning progress,  
in `CLAUDE.local.md`, which is not checked in.

## Goals, in order

1. Learning Lean's kernel. Each change is explained and understood, to
   a certain degree, before it is committed. Code that is easy to read
   and to debug comes before fast code.
2. A good checker. The standard is the type theory, not the official
   kernel: accept what is right (more than the official kernel accepts
   is fine), reject what is wrong, and decline what cannot be checked.
   Right answers are the floor; above it, balance memory and speed.

## Writing code

- Code must be easy to read, to understand and to maintain. For example,
  read node fields through the named accessors (`app_fn`,
  `binding_domain`, ...), not as `x.a`, `x.b`. Positions appear only in
  the low-level code that moves fields around: the reader, node making,
  instantiate, compaction.
- A name is a `NameIdx` and a declaration index a `DeclIdx`; expressions
  and levels are `Idx`. `std::to_underlying` belongs to the same
  low-level code as positions.
- A term read from the file is `Unchecked`. It reaches infer, whnf and
  def eq through `check`, or through `type_of` / `value_of` once its
  declaration is admitted; `as_written()` is for comparing, hashing and
  walking it.
- A cache is a `CacheId` in `src/cache.hpp`, with its key kind in
  `key_kind`; `Caches` then resets and relocates it with the others.
- The official kernel (`src/kernel/type_checker.cpp` and its neighbours
  in the Lean 4 repo) is a good reference for a rule. Where cxxlean
  follows it, use its names (`ensure_pi`, `infer_only`,
  `instantiate_rev`).
- Optimize only where the idea is clear. Skip, for now, anything that
  would need a hand-written structure as complex as a red-black tree.
- Measure every change against the one before it (time and peak memory, on
  Init and on the arena tests), and keep it only if it pays off.

## Testing

- `ctest --test-dir build`: unit tests.
- `tools/run_tests.py arena-tests`: the arena's test package; every
  verdict must stay right.
- `tools/poison_test.sh`: the test build (dead nodes, shortcuts checked
  against their definitions, caches off, reference tables). Run it after
  touching collection, hash-consing or any cache.
- When cxxlean is slow on a declaration, compare unfold counts with the
  official kernel (`SMOKE_ONLY=name build/infer_smoke`,
  `tools/replay_unfolds.lean`) before guessing.

See [docs/testing.md](docs/testing.md).

## Commits and docs

- One change per commit. The message says why: the problem, what was
  measured, the idea, the result.
- With each change, update what it affects: README.md (what it checks,
  limits), docs/testing.md, and docs/design.md when the change is a
  design choice (the problem, the options, the choice and why).
- For an important change, add a line to docs/changelog.md, with a rough
  date: "November 2026: we added / learned / decided ...".
- Keep the history linear: bring branches in by rebasing onto `main`.
- Exports and reference sources live in `data/` (not checked in).
