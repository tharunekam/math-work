#!/usr/bin/env bash
set -euo pipefail
lake build OMAStatements.S_oeis_a353709 > /out/statement-build.log 2>&1
set +e
lake env lean --json -DautoImplicit=false -DmaxHeartbeats=1000000 PrefixCover.lean > /out/lean-messages.jsonl 2> /out/lean-stderr.log
rc=$?
set -e
printf '%s\n' "$rc" > /out/lean.exit
exit "$rc"
