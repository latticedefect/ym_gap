#!/bin/sh
# Run the dag generators (2026-11-21), holding the shared Lean-check lock of scripts/lean_check.sh while the two
# Lean readings run, so no session's check runs at the same time (graph.py and their_wiring.py call `lake env lean`
# directly, outside the queue). Each step is timed into scratch_dag_regen/generate.log.
cd "$(dirname "$0")/.." || exit 2
LOG=scratch_dag_regen/generate.log
LOCK=.lake/lean_check.lock
step() { name=$1; shift; t0=$(date +%s); echo "=== $name start $(date '+%F %T')" >> $LOG
  "$@" > scratch_dag_regen/gen_$name.out 2>&1; rc=$?; echo "=== $name rc=$rc $(( $(date +%s) - t0 ))s" >> $LOG; return $rc; }
while ! mkdir "$LOCK" 2>/dev/null; do
  h=$(cat "$LOCK/pid" 2>/dev/null); [ -n "$h" ] && ! kill -0 "$h" 2>/dev/null && rm -rf "$LOCK"; sleep 5; done
echo $$ > "$LOCK/pid"; echo "dag regeneration (graph.py, their_wiring.py)" > "$LOCK/file"
trap 'rm -rf "$LOCK"' EXIT INT TERM
step graph /usr/bin/python3 scripts/graph.py || exit 1
step their_wiring /usr/bin/python3 scripts/their_wiring.py || exit 1
rm -rf "$LOCK"; trap - EXIT INT TERM
step their_library /usr/bin/python3 scripts/their_library.py
for s in scripts/viewer.py scripts/*view.py; do step "view_$(basename $s .py)" /usr/bin/python3 "$s"; done
echo "=== all done $(date '+%F %T')" >> $LOG
