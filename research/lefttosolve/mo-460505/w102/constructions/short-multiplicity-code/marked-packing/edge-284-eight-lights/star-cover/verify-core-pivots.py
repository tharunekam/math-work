"""Scalar projective verification of the finite input, pivot list and symmetry transports."""
import hashlib
import itertools
import json
from functools import cache
from pathlib import Path

def add(a,b):
    if a+b==0:return 0
    return (a%3+b%3)%3+3*add(a//3,b//3)
neg=[add(i,i) for i in range(2187)]
def rep(a):return min(a,neg[a])
@cache
def other(a,b):return frozenset([rep(add(a,b)),rep(add(a,neg[b]))])
def roots():
    values=iter(map(int,Path('all22.tsv').read_text().split()))
    for i in range(22):
        assert next(values)==i
        n=next(values);c=[next(values) for _ in range(20)]
        blocks=[frozenset(next(values) for _ in range(4)) for _ in range(10)]
        extras={next(values) for _ in range(n)}
        yield c,blocks,extras
    assert list(values)==[]

def check():
    pts=[x for x in range(1,2187) if rep(x)==x]
    supplied=json.load(open('all-pivots.json'));sym=json.load(open('pivot-orbits.json'))
    total=0;reps=0
    for i,(c,blocks,extras) in enumerate(roots()):
        pairs={tuple(sorted((a,b))) for bset in blocks for a,b in itertools.combinations(bset,2)}
        prescribed={v for a,b in pairs for v in other(a,b)}
        prescribed|={v for a in c[:5] for b in c if a!=b for v in other(a,b)}
        cap=set(c)|{v for a,b in itertools.combinations(c,2) for v in other(a,b)}
        piv={z for z in pts if z not in cap and all(other(z,x).isdisjoint(prescribed) for x in c)}
        assert piv==set(supplied[i]['qualifying_pivots'])
        def image(T,x):
            coord=[x//3**k%3 for k in range(7)]
            return rep(sum((sum(a*b for a,b in zip(row,coord))%3)*3**j for j,row in enumerate(T)))
        transforms=[]
        for T in sym[i]['matrices']:
            m={p:image(T,p) for p in pts}
            assert len(set(m.values()))==len(pts) and 0 not in m.values()
            for part in [set(c[:5]),set(c[5:13]),set(c[13:17]),set(c[17:]),extras,piv]:
                assert {m[v] for v in part}==part
            assert {frozenset(m[v] for v in b) for b in blocks}==set(blocks)
            transforms.append(m)
        orbs=sym[i]['orbits'];assert sorted(x for orbit in orbs for x in orbit)==sorted(piv)
        for orbit in orbs:assert {m[min(orbit)] for m in transforms}==set(orbit)
        total+=len(piv);reps+=len(orbs)
    print(f'22 physical cores; {total} pivots; {reps} explicit projective transport classes')
    print('all22.tsv',hashlib.sha256(Path('all22.tsv').read_bytes()).hexdigest())
    assert (total,reps)==(752,517)
if __name__=='__main__':check()
