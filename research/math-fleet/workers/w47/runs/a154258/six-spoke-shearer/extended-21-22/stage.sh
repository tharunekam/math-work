#!/usr/bin/env bash
set -euo pipefail
base="$(git rev-parse --show-toplevel)/research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer"
out="$(realpath -m "$1")"
bash "$base/next-level-hybrid/stage_archive_next.sh" "$out"
for name in archive-incidence-21.json refine-archive-incidence-final-21-22.json frontier-21-22-raw-replay.py archive-21-22-census.json hybrid-21-22-0-12.json hybrid-21-22-12-20.json hybrid-21-22-20-32.json hybrid-21-22-32-45.json triple-free-21-22.json; do
 if test -f "$base/next-level-hybrid/$name"; then cp "$base/next-level-hybrid/$name" "$out/"; fi
done
cp "$base/extended-21-22/"{extend-bounds.json,extended-frontier.json,new-prime-incidence.json,independent_full_screen.cpp,replay-screen.py,replay-extension.py,verify-new-prime.py} "$out/"
cd "$out"
if ! test -f archive-21-22-census.json || ! test -f hybrid-21-22-0-12.json || ! test -f hybrid-21-22-12-20.json; then
 python3 frontier-21-22-raw-replay.py
fi
python3 replay-screen.py
python3 verify-new-prime.py
python3 replay-extension.py
