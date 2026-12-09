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
done < <(python3 -I -c 'import json; print("\n".join(x["name"] for x in json.load(open("/evidence/cleanup/issue84-divisor-density-proof-review/density/checker/manifest.json"))["modules"]))')
rc=0
lean --json DivisorDensityAudit.lean > /out/audit.messages.jsonl 2> /out/audit.stderr.log || rc=$?
printf '%s\n' "$rc" > /out/audit.exit
if [ "$rc" -ne 0 ]; then overall=1; fi
exit "$overall"
