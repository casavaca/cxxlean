#!/bin/sh
# Regenerates recursors.ndjson from Recursors.lean, with the toolchain the
# data/ exports were made with.
set -e
cd "$(dirname "$0")"
T=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc4
$T/bin/lean -o Recursors.olean Recursors.lean
LEAN_PATH=.:$T/lib/lean $T/bin/leanexport Recursors -- \
  MyNat MyList Vec MyEq MyFalse MyOr MyAnd MyExists Box2 B3 Ev Od Tree Forest \
  Inf MyAcc Out > recursors.ndjson
rm Recursors.olean
