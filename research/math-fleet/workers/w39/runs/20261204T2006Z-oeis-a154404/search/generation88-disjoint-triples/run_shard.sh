#!/bin/bash
set -euo pipefail
id=$1; lo=$2; n=$3; k=$4; h=16777216
mkdir -p "shard$id"
p="shard$id"
(time ./odd "$lo" "$n" "$h" "$k" "$p/odd.bin" >"$p/odd.txt") 2>"$p/odd.time" & a=$!
(time ./byte "$lo" "$n" "$h" "$k" "$p/byte.bin" >"$p/byte.txt") 2>"$p/byte.time" & b=$!
wait "$a"; wait "$b"
cmp "$p/odd.bin" "$p/byte.bin"
cmp "$p/odd.txt" "$p/byte.txt"
sha256sum "$p/odd.txt" "$p/odd.bin" > "$p/sha256.txt"
tail -1 "$p/odd.txt" | tee "$p/summary.txt"
printf '0 0\n' > "$p/exit.txt"
