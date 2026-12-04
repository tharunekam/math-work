#!/usr/bin/env bash
set -euo pipefail

test -s .lake/build/lib/lean/FormalConjectures/ErdosProblems/661.olean
test -s Erdos661HelpersAudit.lean

command=(
  lake env lean --json
  -DautoImplicit=false
  -DrelaxedAutoImplicit=false
  -DmaxHeartbeats=2000000
  -DmaxRecDepth=2000
  Erdos661HelpersAudit.lean
)

python3 - "$PWD" "${command[@]}" > /out/compiler-command.json <<'PY'
import json
import sys
print(json.dumps({"cwd": sys.argv[1], "argv": sys.argv[2:]}, indent=2))
PY

compiler_rc=0
"${command[@]}" \
  > /out/lean-messages.jsonl \
  2> /out/lean-stderr.log || compiler_rc=$?

printf '%s\n' "$compiler_rc" > /out/lean.exit
exit "$compiler_rc"
