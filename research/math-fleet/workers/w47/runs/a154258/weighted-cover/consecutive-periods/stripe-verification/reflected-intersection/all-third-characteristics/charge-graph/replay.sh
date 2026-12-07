#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$src/../paired-density/replay.tar.gz"
(cd staged-census && python3 generate-histograms.py)
sha256sum -c histograms.sha256
node "$src/../weighted-order-budget/verify.mjs" --full-phase-arrays > fifteen-graphs.json
python3 "$src/supply-refined.py" . > inputs.tsv
c++ -O2 -std=c++17 "$src/graph.cpp" -lgmpxx -lgmp -o graph
./graph < inputs.tsv > graph-counts.tsv
node "$src/graph-suite.mjs"
cp "$src/results.json" results.json
python3 "$src/total.py"
