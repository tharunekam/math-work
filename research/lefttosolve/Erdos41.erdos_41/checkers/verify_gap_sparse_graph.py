"""Exact ordinary source graph and quartic field-fibre checks."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import hashlib
import json


def check(l,p,q):
    k=(p*pow(q,-1,l))%l
    t=[(x,x*x%l,pow(x,3,l)) for x in range(l)]
    multiplicities=Counter(tuple((k*(u-v)-w)%l for u,v,w in zip(a,b,c))
                           for a in t for b in t if a!=b for c in t)
    assert max(multiplicities.values()) <= 4
    radix=8*(abs(p)+q+1)*l
    A=sorted(x+radix*y+radix**2*z for x,y,z in t)
    triple_sums=[sum(tr) for tr in combinations_with_replacement(A,3)]
    assert len(triple_sums)==len(set(triple_sums))
    E=sorted(b-a for a,b in combinations(A,2))
    assert len(E)==len(set(E))
    inv={q*(b-a):(a,b) for a in A for b in A if a!=b}
    neighbors=[set() for _ in E]
    for i,j in combinations(range(len(E)),2):
        if p*(E[j]-E[i]) in inv:
            neighbors[i].add(j)
            neighbors[j].add(i)
    maxdeg=max(map(len,neighbors))
    local=max((len(neighbors[i]&neighbors[j]) for i in range(len(E)) for j in neighbors[i]),default=0)
    maxrole=0
    for i,ns in enumerate(neighbors):
        roles=[inv[p*(E[j]-E[i])] for j in ns]
        for k in (0,1):
            c=Counter(e[k] for e in roles)
            maxrole=max(maxrole,max(c.values(),default=0))
    assert maxrole<=4 and maxdeg<=4*l and local<=6
    available=set(range(len(E))); chosen=[]
    while available:
        j=min(available,key=lambda v:(len(neighbors[v]&available),v))
        chosen.append(E[j])
        available-=neighbors[j]|{j}
    assert all(p*(a-b) not in inv for a,b in combinations(chosen,2))
    return dict(prime=l,slope=f'{p}/{q}',vertices=len(E),edges=sum(map(len,neighbors))//2,
                largest_field_fibre=max(multiplicities.values()),maximum_degree=maxdeg,
                maximum_common_neighbors_on_edges=local,maximum_neighbor_endpoint_role=maxrole,
                native_independent_gaps=len(chosen),source_triples=len(triple_sums))


if __name__=='__main__':
    print(json.dumps(dict(sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                         rows=[check(l,p,q) for l in [17,31,47] for p,q in [(2,1),(3,2),(1,4),(6,1)]]),indent=2))
