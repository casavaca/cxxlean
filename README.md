# cxxlean

A Lean 4 kernel checker written in C++, for [lean4export](https://github.com/leanprover/lean4export)
ndjson files (format 3.1.x), entered in the [Lean Kernel Arena](https://arena.lean-lang.org/).

It is written to be read. It grew out of one person learning how Lean's
kernel works, one rule at a time, and the code keeps that order: each
function is one rule of the type theory, its comment says the rule and
why it holds, and the names follow the official kernel's. Speed and
memory come after that, though it checks Mathlib in less memory than most
checkers in the arena.

Status: the checker checks axioms, definitions, theorems, opaques,
inductive types (mutual and nested) with their constructors and recursors,
and quotient types, and computes with recursors (iota), Quot.lift /
Quot.ind and Nat / String literals, with GMP arithmetic for Nat functions
whose fingerprint is Lean's own. Terms are hash-consed within a
declaration, and a long computation drops the terms it no longer uses as
it goes. On the arena test package: 207 correct, 0 wrong, with a 300 s
timeout (magma-list-deep-n36 takes 57 s, the official kernel 56 s). Init:
every declaration checked, 17 s, 227 MB peak.

| Milestone | Scope | State |
|---|---|---|
| M0 | Read the ndjson export into flat tables; ids defined before use, no duplicate names | done |
| M1 | Expression core: free variables, instantiate / abstract, infer, whnf, definitional equality, universe level comparison, proof irrelevance, eta | done: infer with checks, whnf (beta, delta, zeta, projections), level equivalence by normalization, definitional equality with lazy delta, proof irrelevance, eta, unit eta and structure eta; declarations checked in file order |
| M2 | Inductive types (generate the recursor and compare), Quot | done: the types of a block (parameters, indices, universe), constructors (parameters, field universes, positivity, return type), recursors generated and compared with the export (large elimination, K, types, rules), iota (with K and structure eta); Quot (the four built-in types, Eq's shape, the rules of lift and ind) |
| M3 | Nat / String literals, nested inductives | done: literals as constructors (infer, iota, projections, def eq), with Nat and String checked to be the usual ones; GMP arithmetic, trusted only for definitions whose fingerprint (SHA-256 over the dependency closure) is Lean's own, 4.34.1 and 4.35.0-rc4; nested inductive types as auxiliary members of the block, with the uniform-occurrence check |
| M4 | Speed and memory | in progress: garbage collection inside a declaration (whnf's loop keeps only what its term still uses); beta and infer put in all arguments in one walk; a constant's value at given levels is made once |

Next: M4, speed and memory.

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
tools/nat_fingerprints.sh               # regenerate src/nat_fingerprints.inc (see the script)
SMOKE_ONLY=name build/infer_smoke data/init.ndjson   # check one declaration, print its unfold counts
lean tools/kernel_unfolds.lean          # the official kernel's unfold counts, to compare
lean --run tools/replay_unfolds.lean FILE NAME   # the same for a declaration of an export file
```

Arena test files:

```sh
curl -LO https://arena.lean-lang.org/lean-arena-tests.tar.gz
mkdir arena-tests && tar -xzf lean-arena-tests.tar.gz -C arena-tests
tools/run_tests.py arena-tests          # -l lists every test
```

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
