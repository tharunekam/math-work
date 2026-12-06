"""Finite regression for the rank-deficit quotient compression lemma."""
from functools import lru_cache
from itertools import combinations
import json

@lru_cache(None)
def partitions(mask):
    if not mask:
        return ((),)
    i = mask & -mask
    out = []
    rest = mask ^ i
    sub = rest
    while True:
        b = i | sub
        for tail in partitions(mask ^ b):
            out.append((b,) + tail)
        if not sub:
            break
        sub = (sub - 1) & rest
    return tuple(out)

def subsets(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0: return
        sub = (sub - 1) & mask

def ids(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]

def triangle_free(A):
    return all(not (A[i] & A[j]) for i in range(len(A)) for j in ids(A[i]))

def independent(A, mask):
    return all(not (A[i] & mask) for i in ids(mask))

def rank(A):
    return max(s.bit_count() for s in subsets((1 << len(A)) - 1) if independent(A, s))

def quotient(A, blocks):
    out = [0] * len(blocks)
    for i, b in enumerate(blocks):
        for j, d in enumerate(blocks):
            if i != j and any(A[u] & d for u in ids(b)):
                out[i] |= 1 << j
    return out

def blowup(A, weights):
    mapping = [i for i,w in enumerate(weights) for _ in range(w)]
    return [sum(1 << j for j,v in enumerate(mapping) if A[u] >> v & 1) for u in mapping]

counts = dict(graphs=0, rank_deficit_partitions=0, triangle_free_quotients=0,
              invalid_quotients=0, weighted_rank_comparisons=0, compressed_rank_checks=0,
              original_lift_checks=0, nontrivial_recovery=0)
for n in range(6):
    pairs = list(combinations(range(n),2))
    full = (1<<n)-1
    for edge in range(1<<len(pairs)):
        A=[0]*n
        for k,(i,j) in enumerate(pairs):
            if edge>>k&1:
                A[i] |= 1<<j
                A[j] |= 1<<i
        if not triangle_free(A): continue
        counts['graphs'] += 1
        ind = [s for s in subsets(full) if independent(A,s)]
        r = [max(s.bit_count() for s in ind if not s & ~b) for b in range(full+1)]
        a=r[full]
        for S in subsets(full):
            gap=a-r[full^S]
            if not gap: continue
            outside=tuple(1<<i for i in ids(full^S))
            for B in partitions(S):
                for t in range(1,gap+1):
                    counts['rank_deficit_partitions'] += 1
                    active=tuple(b for b in B if r[b]>t)
                    blocks=outside+active
                    weights=[1]*len(outside)+[r[b]-t for b in active]
                    Q=quotient(A,blocks)
                    if not triangle_free(Q):
                        counts['invalid_quotients'] += 1
                        continue
                    counts['triangle_free_quotients'] += 1
                    wmax=0
                    for I in subsets((1<<len(Q))-1):
                        if not independent(Q,I): continue
                        selected=ids(I)
                        lifted=sum(r[blocks[i]] for i in selected)
                        assert lifted<=a
                        counts['original_lift_checks'] += 1
                        value=sum(weights[i] for i in selected)
                        if any(i>=len(outside) for i in selected):
                            assert value+t<=lifted
                        wmax=max(wmax,value)
                    C=blowup(Q,weights)
                    assert triangle_free(C)
                    assert rank(C)==wmax
                    counts['weighted_rank_comparisons'] += 1
                    assert rank(C)<=a-t
                    counts['compressed_rank_checks'] += 1
                    assert len(C)==n-S.bit_count()+sum(weights[len(outside):])
                    if active: counts['nontrivial_recovery'] += 1
# C5 shows that the triangle-free quotient hypothesis cannot be dropped.
A=[(1<<((i-1)%5))|(1<<((i+1)%5)) for i in range(5)]
Q=quotient(A,(1<<3,1<<4,0b00111))
assert rank(A)==2 and rank(Q)==1 and not triangle_free(Q)
print(json.dumps(dict(max_n=5,**counts,c5_obstruction=True,passed=True),indent=2))
