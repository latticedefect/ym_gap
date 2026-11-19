#!/bin/sh
# Compile the eight modules of the two-component counterexample in order, writing their oleans, then the axioms receipt.
cd "$(dirname "$0")/.." || exit 2
for m in Z2Poisson Z2Torus Z2Count Z2Vacua Z2Animals Z2Peierls Z2Gauge TwoComponent; do
  echo "== $m"; scripts/lean_check.sh -o YMGap/$m.lean || { echo "FAILED $m"; exit 1; }
done
echo "== axioms"; scripts/lean_check.sh scratch_z2vacua/axioms.lean
