#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
i=$1; lo=$2; N=$3; H=$4
p=shard-$i
[[ ! -e "$p.receipt" ]]
set +e
./odd "$lo" "$N" "$H" > "$p.odd" 2> "$p.odd.log" & x=$!
./full "$lo" "$N" "$H" > "$p.full" 2> "$p.full.log" & y=$!
wait "$x"; a=$?; wait "$y"; b=$?
set -e
[[ "$a" == "$b" && ( "$a" == 0 || "$a" == 2 ) ]]
cmp "$p.odd" "$p.full"
{ echo "shard $i exit $a"; tail -1 "$p.odd"; cat "$p.odd.log" "$p.full.log"; sha256sum "$p.odd" "$p.full"; } > "$p.receipt"
cat "$p.receipt"
