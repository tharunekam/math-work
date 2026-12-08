#!/bin/bash
set -euo pipefail
# Rebuild the preceding exact disjoint baseline from its original inputs.
bash reproduce.sh > baseline-replay.log
python make-orientation.py
g++ -O3 -std=c++17 orientation-driver.cpp -o orientation
g++ -O3 -std=c++17 orientation-control.cpp -o orientation-control
./orientation-control | tee control-orientation.log
./orientation control | tee orientation-positive.log
python run-experiment.py | tee orientation-benchmark.log
