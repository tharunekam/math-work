#!/usr/bin/env bash
set -euo pipefail
base="$(git rev-parse --show-toplevel)/research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer"
out="$1"
kind="$2"
mkdir -p "$out/prior"
cp "$base/rank-six/"{rank6.py,verify_mixed_pair_cert_min.py,mixed_pair_cert_min.json,screen_rank_6.txt} "$out/"
cp "$base/fifteen-refinement/"{rank15.py,rank_inputs.py,rank_inputs.json} "$out/prior/"
cp "$base/fifteen-refinement/complete_pair_certs.json" "$out/"
cp "$base/coupled-latest/raw/"{triple_caps.json,pair20_caps.json,screen_rank_4_5.txt,coupled_latest_receipt.json} "$out/"
cp "$base/coupled-orientation/orientation-counts.txt" "$out/"
# Previously independently verified identical screen; no new screen is claimed here.
cp "$out/screen_rank_6.txt" "$out/screen_rank_6_independent.txt"
if [[ "$kind" == fixed ]]; then
 cp "$base/next-support-six-targets/"next{2,3,4,5,6}_{coupled,expanded}.py "$out/"
 cp "$base/next-level-hybrid/fixed-raw-SHA256SUMS" "$out/raw-recovery-SHA256SUMS"
 cd "$out"
 for n in 2 3 4 5 6; do
   python3 "next${n}_coupled.py" > "next${n}_coupled.log"
   grep "  next_level_batch${n}.json$" raw-recovery-SHA256SUMS | sha256sum -c -
   python3 "next${n}_expanded.py" > "next${n}_expanded.log"
 done
else
 cp "$base/next-level-hybrid/"{hybrid_next_raw.py,verify_hybrid_next_raw.py,replay_all.py,extra-incidence-receipt.json} "$out/"
 cp "$base/hybrid-incidence/partial_incidence.json" "$out/"
 cp "$base/final-pair-ecm/final_pair_ecm.py" "$out/"
 cp "$base/next-level-hybrid/hybrid-raw-SHA256SUMS" "$out/raw-recovery-SHA256SUMS"
 cd "$out"
 python3 replay_all.py > replay.log
fi
sha256sum -c raw-recovery-SHA256SUMS
