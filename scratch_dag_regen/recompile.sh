#!/bin/sh
# Recompile, one at a time through scripts/lean_check.sh, the oleans the pre-flight found stale or unproven
# (2026-11-21). The previous olean is copied to scratch_dag_regen/old_oleans/ first and compared after.
cd "$(dirname "$0")/.." || exit 2
LOG=scratch_dag_regen/recompile.log
for m in "$@"; do
  o=.lake/build/lib/lean/YMGap/$m.olean
  [ -f "$o" ] && cp -p "$o" scratch_dag_regen/old_oleans/$m.olean
  t0=$(date +%s); echo "=== $m start $(date '+%F %T')" >> $LOG
  scripts/lean_check.sh -o YMGap/$m.lean > scratch_dag_regen/check_$m.out 2>&1; rc=$?
  t1=$(date +%s)
  if [ -f scratch_dag_regen/old_oleans/$m.olean ]; then
    if cmp -s "$o" scratch_dag_regen/old_oleans/$m.olean; then same="olean identical"; else same="olean CHANGED"; fi
  else same="new olean"; fi
  echo "=== $m rc=$rc $((t1-t0))s $same" >> $LOG
done
echo "=== all done $(date '+%F %T')" >> $LOG
