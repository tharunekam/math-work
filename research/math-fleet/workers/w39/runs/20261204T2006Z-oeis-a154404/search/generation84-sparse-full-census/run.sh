#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
i=$1; lo=$2; n=$3; h=$4
p=shard-$i
[[ ! -e "$p.receipt" ]]
/usr/bin/time -p -o "$p.primary.time" ./primary "$lo" "$n" "$h" > "$p.primary" & a=$!
/usr/bin/time -p -o "$p.independent.time" ./independent "$lo" "$n" "$h" > "$p.independent" & b=$!
wait "$a"; wait "$b"
cmp "$p.primary" "$p.independent"
{ echo "shard $i exit 0 0"; tail -1 "$p.primary"; cat "$p.primary.time" "$p.independent.time"; sha256sum "$p.primary" "$p.independent"; } > "$p.receipt"
cat "$p.receipt"
