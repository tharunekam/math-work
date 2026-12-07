"""Exact verification of the extremal class-count duals and 109-block witness.

Run in the short-multiplicity-code directory with Python 3.10 or newer.
No optimization software or network access is used.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from math import comb
from pathlib import Path

root = Path(__file__).resolve().parent
read = lambda name: json.loads((root / name).read_text())
sources = read("block-packing-receipt.json")["profiles_after_star_and_neighbor_tests"]
expected = set(tuple(x) for x in sources["432"] + sources["434"])
surviving = (33, 33, 33, 1, 1, 1, 1, 1, 1, 1, 1, 1)
expected.remove(surviving)
confirmed = {}
for cert in read("packing-class-duals.json"):
    n = tuple(cert["threshold"])
    assert n in expected and n not in confirmed
    counts = dict(cert["counts"])
    computed = {w: n[w-1] - (n[w] if w < 12 else 0) for w in range(1, 13)}
    computed[0] = 112 - n[0]
    assert counts == {w: c for w, c in computed.items() if c}
    weight_classes = [w for w, _ in cert["counts"]]
    coefficients = dict(zip(weight_classes, cert["coefficients"], strict=True))
    penalties = {(a,b): s for a,b,s in cert["penalty"]}
    assert all(0 <= a <= b and s >= 0 for a,b,s in cert["penalty"])
    tested = 0
    for block in combinations_with_replacement(sorted(counts), 4):
        if any(v > counts[w] for w, v in Counter(block).items()):
            continue
        left = sum(coefficients[w] for w in block)
        right = sum(penalties.get(pair, 0) for pair in combinations(block, 2))
        assert left <= right
        tested += 1
    true_count = sum(c * (1+3*w) * coefficients[w] for w,c in counts.items())
    capacity = sum(s * (comb(counts[a], 2) if a == b else counts[a]*counts[b])
                   for (a,b),s in penalties.items())
    assert true_count-capacity == cert["gap"] > 0
    assert tested == cert["blockTypes"]
    confirmed[n] = {"block_types": tested, "integer_contradiction": true_count-capacity}
assert set(confirmed) == expected

witness = read("packing-q432-witness.json")
blocks = [tuple(x) for x in witness["blocks"]]
assert len(blocks) == len(set(blocks)) == 109
vertices = Counter(x for block in blocks for x in block)
assert set(vertices) == set(range(112))
assert all(len(set(b)) == len(b) == 4 for b in blocks)
pairs = [p for b in blocks for p in combinations(sorted(b), 2)]
assert len(set(pairs)) == len(pairs) == 654
assert all((v-1) % 3 == 0 for v in vertices.values())
weights = {p:(v-1)//3 for p,v in vertices.items()}
assert Counter(weights.values()) == Counter({0:79,3:32,12:1})
assert weights[witness["pivot"]] == 12
assert [i for i in range(112) if weights[i]==3] == witness["nonpivot_positives"]
assert sum(weights.values()) == 108
moment = sum(w*w for w in weights.values())
assert moment == 432
intersecting = sum(bool(set(p)&set(q)) for p,q in combinations(blocks, 2))
assert intersecting == 2106
print(json.dumps({"integer_duals":len(confirmed),"block_types_replayed":sum(d["block_types"] for d in confirmed.values()),
                  "contradiction_gaps":[v["integer_contradiction"] for v in confirmed.values()],
                  "abstract_witness_blocks":109,"abstract_witness_pairs":654,
                  "squared_weight":moment,"intersecting_pairs":intersecting,"disjoint_pairs":5886-intersecting}, indent=2))
