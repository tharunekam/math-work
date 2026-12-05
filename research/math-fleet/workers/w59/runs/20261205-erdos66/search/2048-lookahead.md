# Three old membership changes are necessary and sufficient at row 2080

The horizon-2048 certificate has 221 members, including every integer from 0 through 39. Its JSON file has SHA-256 `d8e5ee821f70ab973129f3bdb7b2e8497f43417b75f1cba0dc505a4e0b672bed` and Git blob `99a27601da7fbb347d53478000e6ac7b184ada15`. Write $S$ for its members. For each $n\ge64$, set $k=\lfloor\log_2(n+1)\rfloor$. The allowed interval for the ordered sum count is $2k\pm2(1+\lfloor\sqrt{k-1}\rfloor)$.

To satisfy every row from 64 through 2080 requires at least **three membership changes below 2048**. This lower bound permits arbitrary new weights in $[0,1]$ at and above 2048. Three binary changes suffice. Delete 1796, insert 1802 and 1995, and leave all positions from 2048 through 2080 empty. Exact counting gives an admissible value in all 2,017 rows. Row 2080 has 30 representations after these edits.

## Lower bound

Row 2080 permits 14 through 30 ordered representations. Its 16 unordered pairs in the original prefix have smaller summands

```
35 39 126 154 180 272 284 356 440 449 629 784 826 859 1009 1025
```

Each larger summand is 2080 minus the smaller one. These distinct off-diagonal pairs contribute 32. Every successful repair deletes at least one of their 32 endpoints. Every such endpoint exceeds 32.

Write $y_j$ for the new weight at $2048+j$. For $0\le t\le32$, retaining the old positions $0,\ldots,32$ makes the new ordered contribution at $2048+t$ equal to $2\sum_{j=0}^{t}y_j$. No two new summands meet in these rows.

- **One deletion.** Among all 221 possible single deletions, only deleting 2041 or 2045 preserves the lower bounds of every old row $64,\ldots,2047$. Deleting either leaves 12 frozen representations at 2059 and 30 at 2080. The first requires $\sum_{j=0}^{11}y_j\ge1$. The second requires $\sum_{j=0}^{32}y_j=0$.
- **Two deletions.** Each deletion individually must preserve the old lower bounds by monotonicity. Thus both 2041 and 2045 must go. The frozen counts become 10 and 28 at 2059 and 2080. The required prefix sums of the new weights are at least 2 through index 11 and at most 1 through index 32.
- **One deletion and one insertion.** Delete one of the 32 endpoints and insert a previously absent old position. Deleting one endpoint leaves exactly 30 frozen representations at 2080. The insertion may only increase this. A feasible repair therefore forces all $y_0,\ldots,y_{32}$ to vanish because the entire initial block through 32 survives. Among all $32\cdot1827=58{,}464$ exchanges, 62 preserve all old rows. With the new weights zero, none of those 62 satisfies every row through 2080.

The lower bound concerns binary changes below 2048. Its fractional relaxation applies only to the subsequent positions. The obstruction is specific to this certificate.

## A longer finite extension

A separate repair satisfies every row from 64 through 2175. Make the following changes to the same original prefix.

| Operation | Members |
|---|---|
| Delete below 2048 | 1796, 1808, 1842, 2041 |
| Insert below 2048 | 1798, 1831, 2008, 2040 |
| Insert from 2048 onward | 2060, 2076, 2081, 2082, 2107, 2126, 2127, 2131 |

The eight old edits and eight new members yield 229 members below 2176. The optimal edit count for this longer horizon is unproved. The search fixed the prefix below 1792 and solved for the remaining bits. Two variable indices sum to at least 3584, so every row constraint through 2175 is linear in those bits. The verifier below uses exact integer arithmetic for both attainable extensions and for the exhaustive lower bound.

## Reproduce the counts

Run this Python snippet with the path to the pinned certificate as its first argument. NumPy integer convolution gives the ordered count, retaining both orders and counting a diagonal once. The code bounds its integer arrays by far less than $2^{63}$.

```python
import hashlib
import json
import math
from pathlib import Path
import sys

import numpy as np

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == (
    "d8e5ee821f70ab973129f3bdb7b2e8497f43417b75f1cba0dc505a4e0b672bed"
)
S = set(json.loads(raw)["elements"])
H, T = 2048, 2081
assert len(S) == 221 and set(range(40)) <= S and max(S) < H

def bounds(n):
    if n < 64:
        return 0, 4096
    k = (n + 1).bit_length() - 1
    e = 2 * (1 + math.isqrt(k - 1))
    return 2 * k - e, 2 * k + e

def counts(points, limit):
    bits = np.zeros(limit, dtype=np.int64)
    bits[list(points)] = 1
    return np.convolve(bits, bits)[:limit]

lo, hi = np.array([bounds(n) for n in range(T)]).T
base = counts(S, T)
assert np.all((lo[:H] <= base[:H]) & (base[:H] <= hi[:H]))
ends = sorted(x for x in S if 2080 - x in S)
assert len(ends) == 32 and min(ends) == 35 and base[2080] == 32

def after_deletion(x):
    b = np.array(sorted(S - {x}))
    f = base.copy()
    z = x + b
    f[z[z < T]] -= 2
    if 2 * x < T:
        f[2 * x] -= 1
    return b, f

assert [x for x in sorted(S) if np.all(after_deletion(x)[1][:H] >= lo[:H])] == [2041, 2045]
for removed, targets in [({2041}, (12, 30)), ({2045}, (12, 30)), ({2041, 2045}, (10, 28))]:
    assert tuple(counts(S - removed, T)[[2059, 2080]]) == targets

old_ok = longer_ok = 0
for x in ends:
    b, f = after_deletion(x)
    for y in set(range(H)) - S:
        g = f.copy()
        z = y + b
        g[z[z < T]] += 2
        if 2 * y < T:
            g[2*y] += 1
        valid = (lo <= g) & (g <= hi)
        old_ok += bool(valid[:H].all())
        longer_ok += bool(valid.all())
assert (old_ok, longer_ok) == (62, 0)

def check(points, last):
    r = counts(points, last + 1)
    assert all(bounds(n)[0] <= r[n] <= bounds(n)[1] for n in range(64, last + 1))
    return int(r[last])

assert check((S - {1796}) | {1802, 1995}, 2080) == 30
extended = (S - {1796, 1808, 1842, 2041}) | {
    1798, 1831, 2008, 2040, 2060, 2076, 2081, 2082, 2107, 2126, 2127, 2131
}
assert len(extended) == 229 and check(extended, 2175) == 14
print("Minimum 3 old edits through 2080; 8 old edits suffice through 2175.")
```
