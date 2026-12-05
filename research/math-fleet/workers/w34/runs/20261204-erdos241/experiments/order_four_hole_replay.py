"""Exact finite checks of the order-two/four ledgers and half-linear family."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
import json

def vector_sum(group, labels, signs):
    return tuple(sum(t * x for t, x in zip(signs, coords)) % mod
                 for mod, coords in zip(group, zip(*labels)))

def check_groups():
    counts = Counter()
    groups = [(n,) for n in range(2, 21)] + [(2,2),(2,4),(2,6),(2,8),(2,2,2),(2,2,4),(4,4)]
    for dims in groups:
        G = list(product(*(range(n) for n in dims)))
        chars = [k for k in product(range(4), repeat=len(dims))
                 if any(k) and all(n*j % 4 == 0 for n,j in zip(dims,k))]
        vals = {(k,x): sum(a*b for a,b in zip(k,x))%4 for k in chars for x in G}
        def amp(k, X):
            h = Counter(vals[k,x] for x in X)
            return (h[0]-h[2],h[1]-h[3])
        for m in range(1,5):
            for rest in combinations(G[1:],m-1):
                A=(G[0],)+rest
                triples=list(combinations_with_replacement(A,3))
                if len({vector_sum(dims,t,(1,1,1)) for t in triples}) != len(triples):
                    continue
                S={vector_sum(dims,(a,b,c),(1,1,-1)) for a,b,c in product(A,repeat=3)}
                H=set(G)-S
                h=len(H)
                assert 2*len(G)==m**3-m**2+2*m+2*h
                counts['translation_normalized_b3_sets']+=1
                for k in chars:
                    a,b=amp(k,A); s,v=amp(k,H); q=a*a+b*b; c=2*m-2
                    k2=tuple(2*j % 4 for j in k)
                    if not any(k2):
                        assert b==v==0 and a*(q-m+2)==-2*s
                        if 4*h*h+2*h<m-2:
                            assert s==0
                        counts['order_two_instances']+=1
                    else:
                        kap,z=amp(k2,A); assert z==0
                        assert a*(q-c+kap)==-2*s and b*(q-c-kap)==-2*v
                        # Equivalent to condition (5) once the radical is real.
                        gap=c-8*h*h-2*h
                        if 4*h*h+2*h<m-2 and gap>0 and gap*gap>m-2:
                            assert s==v==0
                        counts['order_four_instances']+=1
    return dict(counts)

def check_family():
    cases=0
    for e in range(2,82,2):
        for m in range(e*e-e+3,e*e+e+4,2):
            observed=min(k*abs(k*k-m+2) for k in range(1,m+1,2))
            assert observed==m-3,(e,m,observed)
            cases+=1
    assert cases==40*40+2*40
    return cases

if __name__=='__main__':
    print(json.dumps({'finite_groups':check_groups(),'cardinality_family_cases':check_family()},
                     sort_keys=True))
