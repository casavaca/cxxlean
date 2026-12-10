#!/bin/sh
# Regenerates the test inputs (*.ndjson) from the Lean files next to it,
# with the toolchain the data/ exports were made with.
set -e
cd "$(dirname "$0")"
T=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc4
export LEAN_PATH=.:$T/lib/lean
$T/bin/lean -o Recursors.olean Recursors.lean
$T/bin/leanexport Recursors -- \
  MyNat MyList Vec MyEq MyFalse MyOr MyAnd MyExists Box2 B3 Ev Od Tree Forest \
  Inf MyAcc Out MyProd double double_two add one_add_one by_K by_eta size size_node \
  leftmost leftmost_two Wrap > recursors.ndjson
$T/bin/lean -o Quot.olean Quot.lean
$T/bin/leanexport Quot -- isOdd_three isOdd_two flipP_flipP > quot.ndjson
$T/bin/lean -o Literals.olean Literals.lean
$T/bin/leanexport Literals -- isZero_five isZero_zero five_succ zero_zero succ_four two_add_three ab \
  shiftLeft_zero_huge pow_zero_huge pow_one_huge > literals.ndjson
$T/bin/lean -o Nested.olean Nested.lean
$T/bin/leanexport Nested -- Tree T U Rose P Value W size_three size_one > nested.ndjson
$T/bin/lean -o Eager.olean Eager.lean
$T/bin/leanexport Eager -- under_let closed > eager.ndjson
$T/bin/lean -o EtaMajor.olean EtaMajor.lean
$T/bin/leanexport EtaMajor -- prodMajorNoWhnf andMajorEta andMajorNoWhnf > eta_major.ndjson
$T/bin/lean -o UnitLike.olean UnitLike.lean
$T/bin/leanexport UnitLike -- bar_eq foo_unit_eq dep_eq fn_eq arrow_eq id_arrow_eq > unit_like.ndjson
$T/bin/leanexport UnitLike -- foo_nat_eq > unit_like_foo_nat.ndjson
$T/bin/leanexport UnitLike -- bool_wrap_eq > unit_like_bool_wrap.ndjson
rm Recursors.olean Quot.olean Literals.olean Nested.olean Eager.olean EtaMajor.olean UnitLike.olean
