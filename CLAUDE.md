# CLAUDE.md

Instructions for AI agents (and people) working on cxxlean, a Lean 4
kernel checker for the [Lean Kernel Arena](https://arena.lean-lang.org/).  
Put personal preferences, such as the style of replies or learning progress,  
in `CLAUDE.local.md`, which is not checked in.

## Goals, in order

1. A kernel that can be read and learned from: the code is also the
   teaching material ([docs/tutorial.md](docs/tutorial.md)).
2. A good checker. Right answers are the floor. Balance memory and speed.

## Right and wrong

- The standard is the type theory, not the official kernel: accept what
  is right, reject what is wrong. Never trade soundness for anything.
  Accepting more than the official kernel is fine.
- When a rule cannot be checked (not supported, too big to compute),
  decline; do not guess.

## Writing code

- Before implementing a rule, read the official kernel's function for it
  (`src/kernel/type_checker.cpp` and its neighbours in the Lean 4 repo),
  and use its names (`ensure_pi`, `infer_only`, `instantiate_rev`).
- Code must be easy to read, to understand and to maintain. For example,
  read node fields through the named accessors (`app_fn`,
  `binding_domain`, ...), not as `x.a`, `x.b`. Positions appear only in
  the low-level code that moves fields around: the reader, node making,
  instantiate, compaction.
- Each function implements a rule of the type theory; its comment states
  the rule and why it holds, with an example.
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
  limits), docs/changelog.md, docs/testing.md.
- Exports and reference sources live in `data/` (not checked in).
