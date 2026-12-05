"""Exact verification of the code addresses and of finite interval re-encoding."""
from itertools import combinations, combinations_with_replacement
import json

codes = [(1,(0,)),(4,(0,1)),(13,(0,1,4)),(30,(0,1,5,19))]


def b3(xs):
    triples = list(combinations_with_replacement(xs,3))
    return len({sum(t) for t in triples}) == len(triples)


summary = {"codes":[], "B3_sets":0, "reencoded_sets":0, "nonempty_reencoded_sets":0}
for u, cs in codes:
    residues = sorted(sum(t)%u for t in combinations_with_replacement(cs,3))
    assert len(residues) == len(set(residues))
    summary["codes"].append({"modulus":u,"addresses":cs,"triple_sum_residues":residues})

N = 15
for m in range(5):
    for A in combinations(range(1,N+1),m):
        if not b3(A):
            continue
        summary["B3_sets"] += 1
        for Q in range(1,8):
            for u, cs in codes:
                for R in combinations(range(Q),len(cs)):
                    labels = dict(zip(R,cs))
                    restricted = [a for a in A if a%Q in labels]
                    enc = [1+u*(a//Q)+labels[a%Q] for a in restricted]
                    assert len(enc)==len(set(enc)) and b3(enc)
                    assert all(1<=b<=u*(N//Q+1) for b in enc)
                    summary["reencoded_sets"] += 1
                    summary["nonempty_reencoded_sets"] += bool(enc)
print(json.dumps(summary,sort_keys=True))
