#!/usr/bin/env bash
set -euo pipefail

mkdir -p /out/build
library_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="/out/build:$library_path"

source_rc=0
lean --json -o /out/build/A382837DensityProof.olean A382837DensityProof.lean \
  > /out/A382837DensityProof.messages.jsonl 2> /out/A382837DensityProof.stderr.log || source_rc=$?
printf '%s\n' "$source_rc" > /out/A382837DensityProof.exit

audit_rc=0
lean --json DivisorDensityAudit.lean \
  > /out/audit.messages.jsonl 2> /out/audit.stderr.log || audit_rc=$?
printf '%s\n' "$audit_rc" > /out/audit.exit
test "$source_rc" = 0 && test "$audit_rc" = 0
