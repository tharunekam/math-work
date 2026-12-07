#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
(cd "$src" && python3 total.py)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$src/../paired-density/replay.tar.gz"
(cd staged-census && python3 generate-histograms.py)
sha256sum -c histograms.sha256
node "$src/../weighted-order-budget/verify.mjs" --full-phase-arrays > fifteen-graphs.json
python3 "$src/../charge-graph/supply-refined.py" . > inputs.tsv
c++ -std=c++17 -O2 "$src/star.cpp" -lgmpxx -lgmp -o census
./census < inputs.tsv > computed.tsv
gzip -cd "$src/star-counts.tsv.gz" | cmp - computed.tsv
c++ -std=c++17 -O0 "$src/star-test.cpp" -lgmpxx -lgmp -o star-test
./star-test
