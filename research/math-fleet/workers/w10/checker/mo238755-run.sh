#!/usr/bin/env bash
set -euo pipefail
test -s .lake/build/lib/lean/OMAStatements/S_mo_238755.olean
set +e
lake env lean --json -DautoImplicit=false -DmaxHeartbeats=1000000 Counterexample.lean > /out/lean-messages.jsonl 2> /out/lean-stderr.log
rc=$?
set -e
printf '%s\n' "$rc" > /out/lean.exit
exit "$rc"
