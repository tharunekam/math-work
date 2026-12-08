#!/bin/bash
set -euo pipefail
cd /workspace/scratch/82b69a118bf2/w632
echo >rank11-run/families-0
for n in $(seq 1 11); do
  prev=$((n-1))
  if [[ ! -e rank11-run/complete-$n ]]; then
    node --max-old-space-size=200 eleven-triples.mjs extend "$n" "rank11-run/families-$prev" rank11-run/extensions
    LC_ALL=C sort -u -S 32M -T /tmp rank11-run/extensions -o "rank11-run/families-$n"
    wc -l "rank11-run/families-$n"
    touch "rank11-run/complete-$n"
  fi
done
node --max-old-space-size=200 eleven-triples.mjs check 11 rank11-run/families-11 rank11-run/verified.ndjson
