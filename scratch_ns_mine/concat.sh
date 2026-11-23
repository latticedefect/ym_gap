#!/bin/sh
# concat.sh SRC OUT FILE... : join Lean modules of the navier-stokes repo (Alpöge–Buckmaster, commit ad53419)
# into one file importing Mathlib only; each module's own `noncomputable section` is closed after it.
src=$1; out=$2; shift 2
{ echo "import Mathlib"; echo; }  > "$out"
for f in "$@"; do
  echo "-- ===== $f" >> "$out"
  grep -v '^import ' "$src/$f.lean" >> "$out"
  if grep -q '^noncomputable section' "$src/$f.lean"; then echo "end" >> "$out"; fi
  echo >> "$out"
done
