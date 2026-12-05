"""Verify modular completeness from explicit physical closed decimal words."""
from collections import deque
from fractions import Fraction
from math import gcd
import json
from verify_centered import reversed_graph


def bfs(start,E):
    paths={start:()}
    todo=deque([start])
    while todo:
        s=todo.popleft()
        for t in sorted(E[s]):
            if t not in paths:
                paths[t]=paths[s]+(t,)
                todo.append(t)
    return paths


def unit_part(n):
    n=abs(n)
    if n:
        while n%2==0:n//=2
        while n%5==0:n//=5
    return n


def verify(row,u,v):
    starts,ends,pred=reversed_graph(u,v)
    succ={s:set() for s in pred}
    for t in pred:
        for s in pred[t]:succ[s].add(t)
    w=row['decimal_word'];m=int(w);target_sq=(8*m+1)//(v*v)
    a=int(w[0]);s=(a,-u*u*a);pref=a;anchor=tuple(row['anchor']);M=row['exceptional_modulus']
    assert s in starts
    first=pref if s==anchor else None
    for digit in map(int,w[1:]):
        z=[t for t in succ[s] if t[0]==digit]
        assert len(z)==1
        s=z[0];pref=10*pref+digit
        if s==anchor and first is None:first=pref
    assert s in ends and first is not None and m%5 in (0,1) and gcd(v,10)==1
    assert 8*m+1==v*v*target_sq and (target_sq-row['square_root_residue']**2)%M==0
    after=bfs(anchor,succ);before=bfs(anchor,pred)
    scc=after.keys()&before.keys()
    assert len(scc)==row['branch_states']
    # Each root-to-s path, edge s->t, and t-to-root path is a physical loop.
    # The same anchor is always represented in coordinates (m-first)/v².
    loops=set()
    for s in scc:
        for t in succ[s]&scc:
            suffix=tuple(reversed((anchor,)+before[t][:-1])) if t!=anchor else ()
            # before[t] lists visited states following reverse edges from anchor to t.
            digits=after[s]+(t,)+suffix
            assert digits[-1]==anchor
            curr=anchor;value=0
            for d in digits:
                assert d in succ[curr]
                value=10*value+d[0];curr=d
            A=10**len(digits)
            B,R=divmod((A-1)*first+value,v*v)
            assert R==0
            loops.add((A-1,B))
    ev=list(loops);g=0;used=0
    for i,(a,b) in enumerate(ev):
        for c,d in ev[i+1:]:
            z=a*d-b*c
            if z:
                g=gcd(g,unit_part(z));used+=1
                if M%g==0:
                    return len(loops),g,used
    raise ValueError('literal translation generators do not establish claimed modulus')


if __name__=='__main__':
    rows=json.load(open('centered_all_moduli.json'))
    for key,row in rows.items():
        r=Fraction(key);k,g,n=verify(row,r.numerator,r.denominator)
        print(key,'distinct closed affine maps',k,'verified sufficient modulus',g)
