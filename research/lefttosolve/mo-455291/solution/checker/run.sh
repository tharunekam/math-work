#!/usr/bin/env bash
set -uo pipefail
mkdir -p /out/build
export LEAN_PATH="/out/build:$(lake env printenv LEAN_PATH)"
overall=0
while IFS= read -r name; do
  rc=0
  lean --json -o "/out/build/$name.olean" "$name.lean" > "/out/$name.messages.jsonl" 2> "/out/$name.stderr.log" || rc=$?
  printf '%s\n' "$rc" > "/out/$name.exit"
  if [ "$rc" -ne 0 ]; then overall=1; fi
done < <(python3 -I -c 'import json; print("\n".join(x["name"] for x in json.load(open("/evidence/research/lefttosolve/mo-455291/solution/checker/manifest.json"))["modules"]))')
rc=0
lean --json -o /out/build/SavageStandalone.olean SavageStandalone.lean > /out/SavageStandalone.messages.jsonl 2> /out/SavageStandalone.stderr.log || rc=$?
printf '%s\n' "$rc" > /out/SavageStandalone.exit
if [ "$rc" -ne 0 ]; then overall=1; fi
rc=0
lean --json SavageStandaloneAudit.lean > /out/standalone-audit.messages.jsonl 2> /out/standalone-audit.stderr.log || rc=$?
printf '%s\n' "$rc" > /out/standalone-audit.exit
if [ "$rc" -ne 0 ]; then overall=1; fi
rc=0
lean --json SavageAudit.lean > /out/audit.messages.jsonl 2> /out/audit.stderr.log || rc=$?
printf '%s\n' "$rc" > /out/audit.exit
if [ "$rc" -ne 0 ]; then overall=1; fi
exit "$overall"
