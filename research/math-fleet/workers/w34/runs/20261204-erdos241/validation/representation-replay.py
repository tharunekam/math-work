"""Exact-integer diagnostic replay for Erdős 241 representation bounds.
This is finite evidence only, not a Lean proof or an asymptotic theorem.
"""
import collections
import itertools
import json

def is_b3(a):
    values = [sum(p) for p in itertools.combinations_with_replacement(a, 3)]
    return len(set(values)) == len(values)

def r4_values(a):
    sums = collections.Counter(x + y for x in a for y in a)
    out = collections.Counter()
    for s, ns in sums.items():
        for t, nt in sums.items():
            out[s - t] += ns * nt
    return out

def check_one(a):
    m = len(a)
    if not a:
        return 0
    h = max(a) - min(a)
    differences = {x - y for x in a for y in a}
    r4 = r4_values(a)
    assert r4[0] == 2*m*m-m
    checked = 0
    for t, r in r4.items():
        if t in differences:
            if t:
                assert r == 4*m-4, (a, t, r)
        else:
            assert r <= 2*m
            assert (2*h + abs(t))*r <= 4*m*h, (a, t, r)
            checked += 1
    return checked

counts = collections.Counter()
shifts = 0
for mask in range(1 << 13):
    a = tuple(i for i in range(13) if mask >> i & 1)
    if is_b3(a):
        counts[len(a)] += 1
        shifts += check_one(a)

a = (0, 1, 100, 210, 222)
assert is_b3(a)
r = r4_values(a)[111]
assert 111 not in {x-y for x in a for y in a}
assert r == 8 and (2*222+111)*r == 4*len(a)*222

family = []
for k in range(2, 13):
    base = 10*k
    large = base**(k+1)
    a = tuple(sorted([base**i for i in range(1,k+1)] +
                     [large+i-base**i for i in range(1,k+1)]))
    assert len(set(a)) == 2*k
    assert is_b3(a)
    assert 1 not in {x-y for x in a for y in a}
    r = r4_values(a)[1]
    assert r == 4*(k-1)
    check_one(a)
    family.append({"k": k, "base": base, "size": len(a),
                   "diameter": max(a)-min(a), "r4_at_1": r,
                   "defect_from_2m": 2*len(a)-r})

print(json.dumps({
    "scope": "exact_integer_finite_replay_not_formal_proof",
    "enumeration_interval": [0,12],
    "b3_sets_by_size": dict(sorted(counts.items())),
    "off_difference_shifts_checked": shifts,
    "interval_bound": "(2H+abs(t))*R4(t) <= 4*|A|*H for t outside A-A",
    "sharpness_example": {"A":[0,1,100,210,222], "t":111,
                         "R4":8,"left_side":4440,"right_side":4440},
    "sparse_family": family,
    "exit_status": 0
}, indent=2))
