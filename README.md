# cxxlean

A Lean 4 kernel checker written in C++, for [lean4export](https://github.com/leanprover/lean4export)
ndjson files (format 3.1.x), aimed at the [Lean Kernel Arena](https://arena.lean-lang.org/).
The goal is to check large libraries such as Mathlib in little memory.

Status: the checker checks axioms, definitions, theorems, opaques,
inductive types with their constructors and recursors, and quotient types,
and computes with recursors (iota) and Quot.lift / Quot.ind; it declines
nested inductive types and literals for now. On the arena test package: 177
correct, 0 wrong, 29 declined, 1 timeout (`good/perf/discarded-argument-match`:
exponential without hash-consing, M4).

| Milestone | Scope | State |
|---|---|---|
| M0 | Read the ndjson export into flat tables; ids defined before use, no duplicate names | done |
| M1 | Expression core: free variables, instantiate / abstract, infer, whnf, definitional equality, universe level comparison, proof irrelevance, eta | done: infer with checks, whnf (beta, delta, zeta, projections), level equivalence by normalization, definitional equality with lazy delta, proof irrelevance, eta, unit eta and structure eta; declarations checked in file order |
| M2 | Inductive types (generate the recursor and compare), Quot | done: the types of a block (parameters, indices, universe), constructors (parameters, field universes, positivity, return type), recursors generated and compared with the export (large elimination, K, types, rules), iota (with K and structure eta); Quot (the four built-in types, Eq's shape, the rules of lift and ind) | done |
| M3 | Nat / String literals, nested inductives | |
| M4 | Speed and memory | |

Next: M3, Nat / String literals and nested inductive types.

## Build and run

```sh
cmake -S . -B build -G Ninja && ninja -C build
build/cxxlean [-v] FILE.ndjson     # or read $IN, or stdin
```

Exit codes follow the arena: 0 accept, 1 reject, 2 decline, 3 internal error.

`build/infer_smoke FILE.ndjson` checks every declaration, going on after
errors, and tallies the outcomes by kind of declaration; on a good export it
must report no kernel error and no crash.

## Tests

```sh
ctest --test-dir build                  # unit tests
tests/lean/export.sh                    # regenerate the test inputs from tests/lean/*.lean
```

Arena test files:

```sh
curl -LO https://arena.lean-lang.org/lean-arena-tests.tar.gz
mkdir arena-tests && tar -xzf lean-arena-tests.tar.gz -C arena-tests
tools/run_tests.py arena-tests          # -l lists every test
```
