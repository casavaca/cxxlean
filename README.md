# cxxlean

A Lean 4 kernel checker written in C++, for [lean4export](https://github.com/leanprover/lean4export)
ndjson files (format 3.1.x), aimed at the [Lean Kernel Arena](https://arena.lean-lang.org/).
The goal is to check large libraries such as Mathlib in little memory.

Status: the checker does not give verdicts yet, so every well-formed input is declined.

| Milestone | Scope | State |
|---|---|---|
| M0 | Read the ndjson export into flat tables; ids defined before use, no duplicate names | done |
| M1 | Expression core: free variables, instantiate / abstract, infer, whnf, definitional equality, universe level comparison, proof irrelevance, eta | infer done, in `infer_only` mode (no checks yet); whnf has beta and delta; level equivalence by normalization; definitional equality with lazy delta, proof irrelevance, eta, unit eta and structure eta; projections; turning on the checks in infer next |
| M2 | Inductive types (generate the recursor and compare), Quot | |
| M3 | Nat / String literals, nested inductives | |
| M4 | Speed and memory | |

Plan for the rest of M1: turn on the checks inside infer. Let (zeta), iota and
literals come with M2 / M3. The other whnf rules
(zeta, projections, iota) come with let, structures and inductives.

## Build and run

```sh
cmake -S . -B build -G Ninja && ninja -C build
build/cxxlean [-v] FILE.ndjson     # or read $IN, or stdin
```

Exit codes follow the arena: 0 accept, 1 reject, 2 decline, 3 internal error.

`build/infer_smoke FILE.ndjson` runs infer on every declaration, checks each
value's type against the declared type with definitional equality, and tallies
the outcomes; on a good export it must report no kernel error and no crash.

## Tests

```sh
ctest --test-dir build                  # unit tests
```

Arena test files:

```sh
curl -LO https://arena.lean-lang.org/lean-arena-tests.tar.gz
mkdir arena-tests && tar -xzf lean-arena-tests.tar.gz -C arena-tests
tools/run_tests.py arena-tests          # -l lists every test
```
