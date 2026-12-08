#!/usr/bin/env python3
"""Independent finite checks, not a proof of analytic sieve estimates."""
from itertools import product, combinations
from hashlib import sha256
import json
from pathlib import Path

f = [0, 1]
for k in range(2, 13*17+2):
    f.append(f[-1]+f[-2])
geometry = 0
for L in range(2, 18):
    a = range(L, 2*L+1)
    b = range(3*L, 4*L+1)
    c = range(10*L, 11*L+1)
    d = range(12*L, 13*L+1)
    # Lexicographic traversal in t,s,-j,-i should be strictly increasing.
    # This checks injectivity directly without a hash table.
    last = None
    for t, s, j, i in product(d, c, reversed(b), reversed(a)):
        value = f[t]**2+f[s]-f[j]**2-f[i]
        assert value > 0 and (last is None or value > last)
        last = value
        geometry += 1

edges = tuple(range(16))
# Each edge has one of two vertices in each part. Its unique disjoint edge
# is its four-bit complement. The two whole shifts are two-bit coordinates.
vertices = {e: tuple(2*k+((e>>k)&1) for k in range(4)) for e in edges}
shifts = {e: (e&3, 4+(e>>2)) for e in edges}
subsets = [()] + [(v,) for v in range(8)] + list(combinations(range(8), 2))
checked = shift_checks = forbidden_checks = rounds = 0
for mask in range(1, 1<<16):
    present = [e for e in edges if mask & (1<<e)]
    # Independent weights, bounded by 11.
    w = {e: 1+(e*5+mask)%11 for e in present}
    W = sum(w.values())
    deg4 = [sum(w[e] for e in present if v in vertices[e]) for v in range(8)]
    deg2 = [sum(w[e] for e in present if v in shifts[e]) for v in range(8)]
    D4 = sum(x*x for x in deg4)
    D2 = sum(x*x for x in deg2)
    def maximum_matching(es):
        if not es:
            return 0
        return 2 if any((15^e) in es for e in es) else 1
    assert W*W <= 4*maximum_matching(set(present))*D4
    checked += 1
    for S in subsets:
        kept = {e for e in present if all(v not in shifts[e] for v in S)}
        removed = W-sum(w[e] for e in kept)
        assert removed*removed <= len(S)*D2
        # Each forbidden residual or private prime label removes at most one edge.
        forbidden = {e for e in kept if (e+mask)%5 == 0}
        remain = kept-forbidden
        new = sum(w[e] for e in remain)
        assert W-removed-new <= 11*len(forbidden)
        assert new*new <= 4*maximum_matching(remain)*D4
        shift_checks += 1
        forbidden_checks += 1
    # Use both complete shifts only once across all rounds.
    remaining = set(present)
    used = set()
    while remaining:
        e = min(remaining)
        matching = {e, 15^e} if (15^e) in remaining else {e}
        fresh = {s for x in matching for s in shifts[x]}
        assert len(fresh) == 2*len(matching) and not fresh & used
        used.update(fresh)
        remaining = {x for x in remaining if not fresh.intersection(shifts[x])}
        rounds += 1

print(json.dumps({"scope":"independent finite lexicographic and exact maximum-matching replay only", "geometry_quadruples":geometry,"L_range":[2,17],"nonempty_hypergraphs":checked,"whole_shift_deletion_checks":shift_checks,"forbidden_label_deletion_checks":forbidden_checks,"shift_disjoint_rounds":rounds,"source_sha256":sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
