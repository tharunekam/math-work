#!/usr/bin/env bash
set -euo pipefail

mkdir -p /out/build
library_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="/out/build:$library_path"

source_rc=0
lean --json -o /out/build/A071324Median.olean A071324Median.lean \
  > /out/A071324Median.messages.jsonl 2> /out/A071324Median.stderr.log || source_rc=$?
printf '%s\n' "$source_rc" > /out/A071324Median.exit

audit_rc=0
lean --json DivisorDensityAudit.lean \
  > /out/audit.messages.jsonl 2> /out/audit.stderr.log || audit_rc=$?
printf '%s\n' "$audit_rc" > /out/audit.exit
test "$source_rc" = 0 && test "$audit_rc" = 0
