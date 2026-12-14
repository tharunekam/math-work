#!/bin/bash
set -euo pipefail
i=$1
printf -v id '%02d' "$i"
lo=$((50025364004865+i*16777216))
/usr/bin/time -p -o shards/$id-a.time ./allrows "$lo" 16777216 16777216 9 >shards/$id-a.txt
/usr/bin/time -p -o shards/$id-b.time ./allrows_independent "$lo" 16777216 16777216 9 >shards/$id-b.txt
cmp shards/$id-a.txt shards/$id-b.txt
printf '0 0 0\n' > shards/$id.status
tail -1 shards/$id-a.txt
