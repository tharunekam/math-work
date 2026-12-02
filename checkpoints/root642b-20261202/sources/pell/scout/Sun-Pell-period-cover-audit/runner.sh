#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p rerun
export OPENBLAS_NUM_THREADS=1
python period_cover.py --periods 12 24 36 48 60 72 90 96 120 144 180 240 252 360 420 480 504 720 840 1008 1260 --sample 48 --seconds 30 --output rerun/standard.jsonl
python period_cover.py --periods 1680 2520 5040 --sample 92 --trial-cap 10000000 --seconds 150 --output rerun/large.jsonl
python replay_candidate.py controls/control-known-multiplier1.json controls/control-representable-six.json
python small_grid_control.py > rerun/small-full-grid.json
