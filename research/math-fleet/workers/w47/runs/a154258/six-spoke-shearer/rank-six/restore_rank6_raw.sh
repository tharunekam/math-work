#!/usr/bin/env bash
set -euo pipefail
repo="$(git rev-parse --show-toplevel)"
base="$repo/research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer"
out="$1"
mkdir -p "$out/prior"
cp "$base/rank-six/"{rank6.py,target_coupled_min.py,target_expanded_min.py,verify_mixed_pair_cert_min.py,mixed_pair_cert_min.json,screen_rank_6.cpp,screen_rank_6.txt,replay_remaining.py,raw-recovery-SHA256SUMS} "$out/"
cp "$base/fifteen-refinement/"{rank15.py,rank_inputs.py,rank_inputs.json} "$out/prior/"
cp "$base/fifteen-refinement/complete_pair_certs.json" "$out/"
cp "$base/coupled-latest/raw/"{triple_caps.json,pair20_caps.json,screen_rank_4_5.txt,coupled_latest_receipt.json} "$out/"
cp "$base/coupled-orientation/orientation-counts.txt" "$out/"
cd "$out"
g++ -O3 -std=c++17 screen_rank_6.cpp -o screen6
./screen6 1000000 independent > screen_rank_6_independent.txt
cmp screen_rank_6.txt screen_rank_6_independent.txt
echo '4f67a156eb54e313be08cd9f786331d945219e18888d25a9c3d151b336e73171  screen_rank_6.txt' | sha256sum -c -
python3 target_coupled_min.py > target_coupled.log
echo '16ebe52de68a0154e61dafd91f2f6ce35b4fdb8bfe1490fac45b0d22db58bb5f  target_coupled_receipt.json' | sha256sum -c -
python3 target_expanded_min.py > target_expanded.log
python3 replay_remaining.py > replay_remaining.log
sha256sum -c raw-recovery-SHA256SUMS
cat replay_remaining.log
