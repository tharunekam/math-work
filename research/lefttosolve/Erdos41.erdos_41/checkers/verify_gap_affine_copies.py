"""Finite ordinary B3 checks of forward, reflected, doubled and divided gap copies."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import hashlib
import json


def gaps(xs):
    return {b-a for a,b in combinations(sorted(xs),2)}


def is_b3(xs):
    assert len(xs)==len(set(xs))
    triples = [sum(t) for t in combinations_with_replacement(xs,3)]
    assert len(triples)==len(set(triples))
    return len(triples)


def extend(core, labels):
    # One independent count marker per prescribed remote gap.
    m=16*(max(max(core), max(labels))+1)
    return core + [x for j,d in enumerate(sorted(labels)) for x in (m*8**j,m*8**j+d)]


def check(p,q,h,n,half=False):
    radix=16*(abs(p)+q+1)
    raw=[radix**i for i in range(n)]
    scale=8*(abs(h)+1)
    inputs=[scale*q*x+int(half and j>=n//2) for j,x in enumerate(raw)]
    E=gaps(inputs)
    if half:
        E={e for e in E if e%2==1}
    if p<0:
        h=2*abs(p)*max(inputs)+1
    mapped={int((Fraction(p,q)*e+h).__floor__()) for e in E}
    if h==0 and p>0 and not half:
        shift=16*(max(inputs)+scale*p*max(raw))
        expanded=inputs+[shift+scale*p*x for x in raw]
    else:
        expanded=extend(inputs,mapped)
    ntriples=is_b3(expanded)
    D=gaps(expanded)
    matches=sum((Fraction(p,q)*e+h).__floor__() in D for e in gaps(inputs))
    assert mapped<=D
    assert matches == (n*n//4 if half else n*(n-1)//2)
    return dict(slope=f'{p}/{q}',floor_offset=h if p>0 else 'above-all',n=n,
                selected=matches,ambient=len(expanded),triple_sums=ntriples)


if __name__=='__main__':
    reports=[check(p,q,h,8) for p,q,h in [(2,1,1),(1,2,-1),(3,1,0),(2,3,0),(1,4,0),(-2,1,1),(-1,3,1)]]
    reports.append(check(1,2,0,9,True))
    a=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]
    D=gaps(a); k=max(a)-min(a)
    assert sum(k-e in D for e in D)==2*(len(a)-2)
    assert all(2*e not in D for e in D)
    print(json.dumps(dict(script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          cases=reports,diameter_reflections=2*(len(a)-2)),indent=2))
