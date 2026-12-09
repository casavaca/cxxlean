# cxxlean

A Lean 4 kernel checker written in C++, for [lean4export](https://github.com/leanprover/lean4export)
ndjson files (format 3.1.x), entered in the [Lean Kernel Arena](https://arena.lean-lang.org/).

cxxlean was written by Claude (Anthropic), directed by me, as a way for me
to learn how Lean's kernel works. Before each part was written, we worked
through it with the official kernel's source and small examples until I
understood it. The reasoning behind each step is in its commit message.

How the kernel works, from the simplest version up: [docs/tutorial.md](docs/tutorial.md).
How it got fast and small, how its code got better, and why: [docs/design.md](docs/design.md).
What changed since: [docs/changelog.md](docs/changelog.md).
How it is tested: [docs/testing.md](docs/testing.md).

## What it checks

Everything the official kernel checks, by the same rules (Lean 4.35);
the exceptions are under Limits. The standard is the type theory, not the
official kernel: what is right is accepted and what is wrong rejected,
and where the official kernel rejects something right, cxxlean may
accept it.

Some rules come from Lean's master kernel, after 4.35. Any two terms of
a unit-like type are equal, and unit-like covers more types there
(lean4#15372): a structure whose fields are all proofs or unit-like, and
a function type into a unit-like type.

## Results

TODO: copy, or link to, the arena's results.

## Limits

* Unsafe and partial declarations are declined, not checked (Lean's
  exporter leaves them out unless asked; a safe declaration that uses one
  is rejected).
* A term nested too deep for the stack crashes the checker instead of
  declining.
* What it cannot afford, it declines: a declaration that makes too many
  new terms, a number too large to compute with, or a literal opened one
  layer at a time too often (structural recursion on a huge number).

The bounds are constants, set by hand; any of them can be raised if a
real library needs it:

| bound | value | constant |
|---|---|---|
| stack of the checking thread | 1 GiB | `kStackBytes`, `src/stack.hpp` |
| new terms in one declaration | 2^26, about 0.8 GB | `kMaxDeclTerms`, `src/typecheck.hpp` |
| size of a number | 128 MB (the official kernel rejects a larger one) | `kMaxNatBytes`, `src/literal.cpp` |
| literal layers opened in one declaration | 10^7 | `kLitSteps`, `src/typecheck.hpp` |
| how far an export id may skip ahead | 2^16 | `kMaxGap`, `src/export.cpp` |

## Build and run

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
build/cxxlean [-v] FILE.ndjson     # or read $IN, or stdin
```

Exit codes follow the arena: 0 accept, 1 reject, 2 decline, 3 internal
error. It needs a C++23 compiler and GMP.

`build/infer_smoke FILE.ndjson` checks every declaration, continuing past
errors, and tallies the outcomes by kind of declaration.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
