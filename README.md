# cxxlean

A Lean 4 kernel checker written in C++, for [lean4export](https://github.com/leanprover/lean4export)
ndjson files (format 3.1.x), aimed at the [Lean Kernel Arena](https://arena.lean-lang.org/).
The goal is to check large libraries such as Mathlib in little memory.

Status: the reader is done (names, levels, expressions, declarations, inductive blocks);
type checking is not implemented yet, so every well-formed input is declined.

## Build and run

```sh
cmake -S . -B build -G Ninja && ninja -C build
build/cxxlean [-v] FILE.ndjson     # or read $IN, or stdin
```

Exit codes follow the arena: 0 accept, 1 reject, 2 decline, 3 internal error.

## Tests

```sh
curl -LO https://arena.lean-lang.org/lean-arena-tests.tar.gz
mkdir arena-tests && tar -xzf lean-arena-tests.tar.gz -C arena-tests
tools/run_tests.py arena-tests          # -l lists every test
```
