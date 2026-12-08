# Apex-deleted Vega donor at independence ratio 7/18

On the ordered Vega donor induced by vertices 0 through 13, let the nonnegative vertex capacities have total one. Assume vertices 0 through 7 have total capacity at least one half and every independent set has capacity at most 7/18. Some half of the capacities has ordered edge energy at most 1/25 − 1/750000, where each undirected edge contributes twice the product of its endpoint weights.

The file `alpha-7-18.json.gz` is a compressed rational certificate. Its uncompressed SHA-256 is `d3afdb10d42d63e2cf24b5387697ef7cf86dfcceb37f1a32577a4c2f4506b1e4`. The independent standard-library checker at commit `675219109307a892a247f490e075ebd836aade94` verifies the degree-two certificates for all 172 leaves of the 343-node covering tree. Two graph involutions let the checker assume vertex 8 has maximum capacity among 8, 9, 11 and 12. Its check_domain function verifies this orbit directly.

From this directory, run

```sh
gzip -dc alpha-7-18.json.gz > /tmp/apex-deleted-7-18.json
python3 ../apex-deleted-two-bounds/check.py --certificate /tmp/apex-deleted-7-18.json \
  --alpha 7/18 --mask 16383 --heavy 0,1,2,3,4,5,6,7 \
  --order 8,9 --order 8,11 --order 8,12 > /tmp/apex-deleted-replay.json
python3 - <<'PY'
import json
from fractions import Fraction
with open('/tmp/apex-deleted-replay.json') as stream:
    leaves = json.load(stream)['leaves']
saving = min(Fraction(leaf['uniform_saving']) for leaf in leaves)
assert len(leaves) == 172 and saving > Fraction(1, 750000)
print(saving)
PY
```
