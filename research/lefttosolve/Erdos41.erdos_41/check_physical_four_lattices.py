from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import json

base = Path(__file__).parent
cases = json.loads((base / "receipts/physical-four-relation-lattices.json").read_text())["cases"]
for case in cases:
    a = case["row"]
    n = len(a)
    c = case["integral_certificate"]
    rows = c["relations"]
    slope = c["slope"]
    assert sum(slope) == 0 and sum(x*y for x,y in zip(slope, a)) == 1
    triples = list(combinations_with_replacement(a, 3))
    assert len({sum(t) for t in triples}) == len(triples)
    for rel, (high, low) in zip(rows, case["certificates"][0]["multisets"], strict=True):
        h, l = Counter(high), Counter(low)
        assert len(high) == len(low) == 4
        assert sum(a[i] for i in high) == sum(a[i] for i in low)
        assert rel == [h[i]-l[i] for i in range(n)]
    for i, (target, coefficients) in enumerate(zip(c["targets"], c["weights"], strict=True), 1):
        assert target == [int(i==j) - int(j==0) - a[i]*slope[j] for j in range(n)]
        assert [sum(w * r[j] for w,r in zip(coefficients, rows, strict=True)) for j in range(n)] == target
    assert len(c["targets"]) == n-1
    print(f"rank {n}: {len(rows)} genuine four-sum rows generate every integral degree-and-physical-sum relation")
