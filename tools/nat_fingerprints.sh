#!/bin/sh
# Regenerates src/nat_fingerprints.inc: the fingerprints of Lean's own Nat
# functions that GMP may compute, for each Lean version listed below.
#
# For each version it exports those functions (with everything they use)
# from that version's Init, then runs build/nat_fingerprints on the export.
# The exporter must come from the same Lean version as the Init it reads:
# 4.35.0-rc4 and 4.35.0 ship one (leanexport); for 4.34.1, lean4export is built from
# its v4.34.0 tag (no v4.34.1 tag exists) in data/lean4export-4.34:
#
#   git clone https://github.com/leanprover/lean4export data/lean4export-4.34
#   cd data/lean4export-4.34 && git checkout v4.34.0 &&
#     echo leanprover/lean4:v4.34.1 > lean-toolchain && lake build
set -e
cd "$(dirname "$0")/.."
OPS="Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.pow"
TC=$HOME/.elan/toolchains
mkdir -p data/natops
LEAN_PATH=$TC/leanprover--lean4---v4.34.1/lib/lean \
  data/lean4export-4.34/.lake/build/bin/lean4export Init -- $OPS > data/natops/v4.34.1.ndjson
for v in 4.35.0-rc4 4.35.0; do
  LEAN_PATH=$TC/leanprover--lean4---v$v/lib/lean \
    $TC/leanprover--lean4---v$v/bin/leanexport Init -- $OPS > data/natops/v$v.ndjson
done
{
  echo "// Made by tools/nat_fingerprints.sh: {function, Lean version, fingerprint}."
  for f in data/natops/v4.34.1.ndjson data/natops/v4.35.0-rc4.ndjson data/natops/v4.35.0.ndjson; do
    build/nat_fingerprints "$f"
  done
} > src/nat_fingerprints.inc
