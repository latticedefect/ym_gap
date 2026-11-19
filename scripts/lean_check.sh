#!/bin/sh
# scripts/lean_check.sh — one command-line Lean check at a time, across every session, and only with memory free.
#
# Several Claude sessions work in this folder at once. On 2026-11-18 their single-file checks ran together and filled
# swap twice (24 of 25.6 GB), which slows every check and risks the system killing processes. This script queues them.
#
#   scripts/lean_check.sh YMGap/<M>.lean              check one file (lake env lean -M 30000)
#   scripts/lean_check.sh -o YMGap/<M>.lean           check it and write its olean, so later files can import it
#   scripts/lean_check.sh scratch_<x>/<file>.lean     any file, e.g. an axioms receipt
#
# It waits (printing a line every minute) until no other check holds the lock and the system has at least
# LEAN_CHECK_MIN_FREE percent of memory free (default 30, from `memory_pressure`), then runs the check and releases the
# lock. A lock left by a process that is gone is taken over. Run from the ym_gap folder. Exit code: Lean's.
set -u
cd "$(dirname "$0")/.." || exit 2
LOCK=.lake/lean_check.lock
MIN_FREE=${LEAN_CHECK_MIN_FREE:-30}
OUT=""
if [ "${1:-}" = "-o" ]; then
  shift
  m=$(basename "$1" .lean)
  OUT="-o .lake/build/lib/lean/YMGap/$m.olean"
fi
[ -f "${1:-}" ] || { echo "lean_check: no file '${1:-}'" >&2; exit 2; }
mkdir -p .lake
waited=0
while :; do
  if mkdir "$LOCK" 2>/dev/null; then
    echo $$ > "$LOCK/pid"; echo "$1" > "$LOCK/file"
    break
  fi
  holder=$(cat "$LOCK/pid" 2>/dev/null || echo "")
  if [ -n "$holder" ] && ! kill -0 "$holder" 2>/dev/null; then
    rm -rf "$LOCK"; continue          # the holder is gone: take the lock over
  fi
  [ $((waited % 60)) -eq 0 ] && echo "lean_check: waiting for $(cat "$LOCK/file" 2>/dev/null) (pid $holder)" >&2
  sleep 5; waited=$((waited + 5))
done
trap 'rm -rf "$LOCK"' EXIT INT TERM
while :; do
  free=$(memory_pressure 2>/dev/null | sed -n 's/.*free percentage: \([0-9]*\)%.*/\1/p')
  [ -z "$free" ] || [ "$free" -ge "$MIN_FREE" ] && break
  [ $((waited % 60)) -eq 0 ] && echo "lean_check: waiting for memory ($free% free, need $MIN_FREE%)" >&2
  sleep 5; waited=$((waited + 5))
done
# shellcheck disable=SC2086
lake env lean -M 30000 $OUT "$1"
