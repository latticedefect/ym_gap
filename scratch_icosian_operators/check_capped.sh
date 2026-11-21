#!/bin/sh
# scratch_icosian_operators/check_capped.sh CAP_MB SECONDS file.lean [more lean args]
# The lock of scripts/lean_check.sh (one command-line check at a time across sessions), with a lower memory cap and a
# time limit, for measuring single decide +kernel theorems of IcosianOperators. Run from ym_gap/.
set -u
cd "$(dirname "$0")/.." || exit 2
CAP=$1; SECS=$2; shift 2
LOCK=.lake/lean_check.lock
while :; do
  if mkdir "$LOCK" 2>/dev/null; then echo $$ > "$LOCK/pid"; echo "$1" > "$LOCK/file"; break; fi
  holder=$(cat "$LOCK/pid" 2>/dev/null || echo "")
  if [ -n "$holder" ] && ! kill -0 "$holder" 2>/dev/null; then rm -rf "$LOCK"; continue; fi
  sleep 5
done
trap 'rm -rf "$LOCK"' EXIT INT TERM
/usr/bin/time -l perl -e 'alarm shift; exec @ARGV' "$SECS" lake env lean -M "$CAP" "$@" 2>&1 |
  grep -v "^ *0 \|page reclaims\|context switches\|instructions retired\|cycles elapsed\|page faults\|signals received"
