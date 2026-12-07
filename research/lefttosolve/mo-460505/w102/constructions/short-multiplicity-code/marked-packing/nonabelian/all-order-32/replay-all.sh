#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
node central-extensions.mjs > "$out/groups"
cmp "$out/groups" group-census.json
node screen-nonabelian.mjs group-census.json > "$out/counts"
cmp "$out/counts" nonabelian-packing-counts.json
node classify-positive-actions.mjs group-census.json nonabelian-packing-counts.json > "$out/reps"
cmp "$out/reps" nonabelian-representatives.json
node whole-block-cubic.mjs group-census.json nonabelian-representatives.json > "$out/cubic"
cmp "$out/cubic" whole-block-cubic.json
node whole-block-degree-three.mjs group-census.json nonabelian-representatives.json whole-block-cubic.json > "$out/degree3"
cmp "$out/degree3" whole-block-degree-three.json
node check-last-regular-class.mjs group-census.json nonabelian-representatives.json last-regular-class.json
node verify-coverage.mjs > "$out/coverage"
cmp "$out/coverage" coverage-receipt.json
cat "$out/coverage"
