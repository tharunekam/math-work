"""Exact finite replays for DYADIC-SUBTREE-TAIL.md (Python standard library)."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import prod


def forest(L, nodes, enumerate_marks):
    """A node (e, children) has v+1 = 2**e times its children's product."""
    X = 1 << L
    values, exponents, subtrees = [], [], []
    used = set()
    for i, (e, children) in enumerate(nodes):
        assert e >= 1 and all(c < i and c not in used for c in children)
        assert len(set(children)) == len(children)
        used.update(children)
        v = (1 << e) * prod(values[c] for c in children) - 1
        K = e + sum(exponents[c] for c in children)
        sub = (1 << i) | sum(subtrees[c] for c in children)
        assert K > L and v > 0
        values.append(v)
        exponents.append(K)
        subtrees.append(sub)
        assert v * prod(Q(w+1, w) for j,w in enumerate(values) if sub & (1 << j)) == 1 << K
    W = prod(Q(v+1, v) for v in values)
    U = sum(Q(X, 1 << K) for K in exponents)
    T = X * (W-1) / W
    assert U >= T
    comparable = all(subtrees[j] & (1 << i) for i in range(len(nodes)) for j in range(i+1, len(nodes)))
    assert (U == T) == comparable
    if enumerate_marks:
        denominator = prod(v+1 for v in values)
        mass = surplus = expected = any_mark = 0
        for mask in range(1 << len(nodes)):
            weight = prod(v for i,v in enumerate(values) if not mask & (1 << i))
            count = sum(bool(mask & (1 << i)) and not (mask & (sub ^ (1 << i)))
                        for i,sub in enumerate(subtrees))
            mass += weight
            expected += count * weight
            any_mark += int(bool(mask)) * weight
            surplus += max(0, count-1) * weight
        assert mass == denominator
        assert Q(expected, denominator) == U / X
        assert Q(any_mark, denominator) == 1 - 1 / W
        assert Q(surplus, denominator) == (U-T) / X
    return W, U, T


def main():
    counts = dict(marked_forests=0, mark_patterns=0, unary_cyclotomic_chains=0,
                  two_subtree_extensions=0, dyadic_multisets=0, conditional_digit_checks=0)
    digest = sha256()
    def record(*row):
        digest.update((' '.join(map(str, row))+'\n').encode())

    for n in range(1, 6):
        for parents in product(*(tuple(range(i+1,n))+(None,) for i in range(n))):
            children = [tuple(i for i,p in enumerate(parents) if p==j) for j in range(n)]
            for L in (2,5,8):
                nodes = [(1+i%3 if c else L+2+i%2,c) for i,c in enumerate(children)]
                W,U,T = forest(L,nodes,True)
                counts['marked_forests'] += 1
                counts['mark_patterns'] += 1 << n
                record(n,parents,L,W,U,T)

    for L in range(1,9):
        u = Q(1,1 << L)
        for q in (3,5,7,11,13):
            ranks = [2*t*L+i for t in range((q-1)//2) for i in range(1,L+1)]
            nodes = [(L+ranks[0],())]+[(b-a,(i,)) for i,(a,b) in enumerate(zip(ranks,ranks[1:]))]
            W,U,T = forest(L,nodes,len(nodes)<=8)
            assert W == (1+u)/(1+u**q) and U == T == (1-u**(q-1))/(1+u)
            assert U >= 1-u and (U == 1-u) == (q==3)
            counts['unary_cyclotomic_chains'] += 1
            record(L,q,ranks,W,U)

    for L in (5,6,10):
        u = Q(1,1 << L)
        for d in (4,5,6):
            base=[(L+1,()),(1,(0,)),(L+3,())]+[(1,(i-2,)) for i in range(4,d+1)]
            for extra in ([], [(1,(1,d-1))], [(L+11,())],
                          [(L+11,()), (1,(1,d-1,d))], [(2,(1,)), (1,(d-1,))]):
                W,U,T=forest(L,base+extra,True)
                if U >= 1:
                    continue
                alpha, beta = Q(3,4), Q(1,4)-Q(1,1 << d)
                assert alpha*beta*u <= U-T <= (alpha*beta+W**2/(1 << d))*u
                counts['two_subtree_extensions'] += 1
                record(L,d,extra,W,U,T)
    assert Q(1,32)+Q(9,64)+Q(1,16)*Q(33,32)**2 < Q(1,4)
    assert Q(9,64) > Q(1,8)

    for n in range(1,8):
        for ranks in combinations_with_replacement(range(1,10),n):
            units = sum(1 << (9-h) for h in ranks)
            if units >= 512:
                continue
            canonical = [h for h in range(1,10) if units & (1 << (9-h))]
            assert len(canonical) <= len(ranks) and sum(canonical) <= sum(ranks)
            for L in range(1,9):
                base = 512-(1 << (9-L))
                if units < base:
                    continue
                assert canonical[:L] == list(range(1,L+1))
                assert n >= L and sum(ranks) >= L*(L+1)//2
                if units > base:
                    assert n >= L+1 and sum(ranks) >= (L+1)*(L+2)//2
                if Q(1,8) < Q(units-base,1 << (9-L)) < Q(1,4):
                    assert canonical[L] == L+3 and canonical[L+1] >= L+4
                    assert n >= L+2 and sum(ranks) >= L*(L+1)//2+2*L+7
                counts['conditional_digit_checks'] += 1
            counts['dyadic_multisets'] += 1
            record(ranks,canonical)
    print(json.dumps(dict(**counts, trace_sha256=digest.hexdigest()), indent=2))


if __name__ == '__main__':
    main()
