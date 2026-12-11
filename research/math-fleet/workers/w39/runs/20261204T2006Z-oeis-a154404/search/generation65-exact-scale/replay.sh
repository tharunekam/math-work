#!/usr/bin/env bash
set -euo pipefail
# Run from a clean checkout at this packet's directory. Raw streams are regenerated.
work="$(mktemp -d)"
g++ -O3 -std=c++17 -Wall -Wextra ../generation64-packed-count/packed.cpp -o "$work/packed-exe"
g++ -O3 -std=c++17 -Wall -Wextra ../generation64-packed-count/direct.cpp -o "$work/direct-exe"
lo=50014277410817
mkdir -p "$work"/{packed,shard0,shard1,shard2,shard3}
(cd "$work/packed"; ../packed-exe "$lo" 16777216 > run.log) &
pids=($!)
for i in 0 1 2 3; do
 (cd "$work/shard$i"; ../direct-exe "$((lo+i*4194304))" 4194304 > run.log) &
 pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
cat "$work"/shard{0,1,2,3}/direct.tsv | cmp - "$work/packed/packed.tsv"
sha256sum "$work/packed/packed.tsv" "$work"/shard{0,1,2,3}/direct.tsv
python3 audit_min.py 50014287075753 11
