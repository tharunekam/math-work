#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
base=$(CDPATH= cd -- "$src/../../../.." && pwd)
(cd "$src" && python3 total.py)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$src/../paired-density/replay.tar.gz"
mkdir ter
(cd ter && tar -xzf "$src/../ternary-4374/proofs.tar.gz")
cp "$src/../41-181/binary-masses.json" .
cp "$base/five-primary-certificates/mod55-projections.json" mod55.json
(cd staged-census && python3 generate-histograms.py)
sha256sum -c histograms.sha256
node "$src/../weighted-order-budget/verify.mjs" --full-phase-arrays > fifteen-graphs.json
python3 "$src/../charge-graph/supply-refined.py" . > inputs.tsv
node "$src/complement41.mjs" "$base/five-primary-certificates" > complement41.ndjson
node "$src/complement107.mjs" > complement107.ndjson
node "$src/phase41.mjs"
node "$src/phase107.mjs"
python3 "$src/projection.py"
python3 "$src/project-merge.py" < inputs.tsv > projected.tsv
c++ -std=c++17 -O2 "$src/../star-census/star.cpp" -lgmpxx -lgmp -o census
./census < projected.tsv > observed.tsv
gzip -cd "$src/final-counts.tsv.gz" | cmp - observed.tsv
