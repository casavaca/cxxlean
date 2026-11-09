#!/bin/sh
# Regenerates the test inputs recursors.ndjson and quot.ndjson from
# Recursors.lean and Quot.lean, with the toolchain the data/ exports were
# made with.
set -e
cd "$(dirname "$0")"
T=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc4
export LEAN_PATH=.:$T/lib/lean
$T/bin/lean -o Recursors.olean Recursors.lean
$T/bin/leanexport Recursors -- \
  MyNat MyList Vec MyEq MyFalse MyOr MyAnd MyExists Box2 B3 Ev Od Tree Forest \
  Inf MyAcc Out MyProd double double_two add one_add_one by_K by_eta size size_node \
  leftmost leftmost_two > recursors.ndjson
$T/bin/lean -o Quot.olean Quot.lean
$T/bin/leanexport Quot -- isOdd_three isOdd_two flipP_flipP > quot.ndjson
rm Recursors.olean Quot.olean
