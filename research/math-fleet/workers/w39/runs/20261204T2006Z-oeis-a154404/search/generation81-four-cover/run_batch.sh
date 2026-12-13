#!/usr/bin/env bash
set -euo pipefail
# The four completed pilot shards have disjoint ranges and their own H values.
# Remaining shards have 2^26 targets and H=2^28. Start after the fourth pilot.
lo0=50016026435585
N=67108864
H=268435456
run_shard() {
  local i=$1 tag; local lo=$((lo0+i*N))
  printf -v tag '%03d' "$i"
  ./cover_full "$lo" "$N" "$H" > "shards/$tag.full.tmp"
  ./cover_parity "$lo" "$N" "$H" > "shards/$tag.parity.tmp"
  cmp "shards/$tag.full.tmp" "shards/$tag.parity.tmp"
  mv "shards/$tag.full.tmp" "shards/$tag.txt"
  rm "shards/$tag.parity.tmp"
  tail -1 "shards/$tag.txt"
}
export -f run_shard
export lo0 N H
seq "${1:-0}" "${2:-63}" | xargs -r -P 4 -n 1 bash -c 'set -euo pipefail; run_shard "$1"' _
