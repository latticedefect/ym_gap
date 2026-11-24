#!/bin/sh
# One job per line: L beta seed. 200 thermal sweeps, 400 measurements every 2 sweeps, 2 overrelaxations, loops to 6.
cd "$(dirname "$0")/.."
while read L b s; do
  echo "/opt/homebrew/bin/python3 scratch_projection/proj.py $L $b 200 400 2 2 6 $s scratch_projection/runs/L${L}_b${b}.json"
done <<JOBS | xargs -P 9 -I{} sh -c {}
12 1.8 1
12 2.0 2
12 2.2 3
12 2.3 4
12 2.4 5
12 2.5 6
16 2.5 7
16 2.6 8
16 2.7 9
JOBS
