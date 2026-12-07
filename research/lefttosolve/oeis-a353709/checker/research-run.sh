#!/usr/bin/env bash
set -euo pipefail
test -s .lake/build/lib/lean/OMAStatements/S_oeis_a353709.olean
test -s GreedyPriorityAudit.lean
compiler_rc=0
lake env lean --json -DautoImplicit=false -DmaxHeartbeats=1000000 GreedyPriorityAudit.lean \
  > /out/lean-messages.jsonl 2> /out/lean-stderr.log || compiler_rc=$?
printf '%s\n' "$compiler_rc" > /out/lean.exit
exit "$compiler_rc"
