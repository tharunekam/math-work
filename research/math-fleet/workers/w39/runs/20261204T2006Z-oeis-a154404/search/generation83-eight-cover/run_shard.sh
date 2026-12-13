#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
i=$1; lo=$2; N=$3; H=$4
p=shard-$i
[[ ! -e "$p.receipt" ]]
set +e
/usr/bin/time -p -o "$p.binary.time" ./binary "$lo" "$N" "$H" > "$p.binary" 2> "$p.binary.log" & x=$!
/usr/bin/time -p -o "$p.unary.time" ./unary "$lo" "$N" "$H" > "$p.unary" 2> "$p.unary.log" & y=$!
wait "$x"; a=$?; wait "$y"; b=$?
set -e
[[ "$a" == "$b" && ( "$a" == 0 || "$a" == 3 ) ]]
cmp "$p.binary" "$p.unary"
{ echo "shard $i exit $a"; tail -1 "$p.binary"; cat "$p.binary.log" "$p.unary.log" "$p.binary.time" "$p.unary.time"; sha256sum "$p.binary" "$p.unary"; } > "$p.receipt"
cat "$p.receipt"
