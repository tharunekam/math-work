#!/bin/sh
set -eu
# Run from charge-graph in a checkout at or following this commit.
tar -xzf ../paired-density/replay.tar.gz
(cd staged-census && python3 generate-histograms.py)
sha256sum -c histograms.sha256
node ../weighted-order-budget/verify.mjs --full-phase-arrays > fifteen-graphs.json
python3 supply-refined.py . > refined-inputs.tsv
c++ -O2 -std=c++17 graph.cpp -lgmpxx -lgmp -o graph
./graph < refined-inputs.tsv > graph-counts.tsv
node graph-suite.mjs
python3 total.py
