"""Exact Bernstein certificates with two exceptional masses and sixteen equal remaining masses."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement,permutations
from pathlib import Path
import json
P=Path(__file__).resolve().parent
order=list(combinations_with_replacement(range(3),3))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def twice(a):return tuple(2*x for x in a)

def prove(key):
    D,E,C,d,e,i,j,dir=key
    fw=int(dir==1);bw=int(dir==-1)
    background=108-d-e-i-j+fw+bw
    @lru_cache(None)
    def F(t):
        x,y,z=t
        ordinary=(485-D-E+C)*z**3+(D-C)*x*z*z+(E-C)*y*z*z+C*x*y*z
        arcs=(background*z**3 +(d-fw)*x*x*z+(e-bw)*y*y*z +
              (i-bw)*x*z*z+(j-fw)*y*z*z+fw*x*x*y+bw*x*y*y)
        return 5*(x+y+16*z)**3-9*(6*ordinary+3*arcs)
    @lru_cache(None)
    def polar(a,b,c):
        return F(add(add(a,b),c))-F(add(a,b))-F(add(a,c))-F(add(b,c))+F(a)+F(b)+F(c)
    nodes=leaves=depth=convex=0
    def verify(v,k):
        nonlocal nodes,leaves,depth,convex
        nodes+=1
        if any(F(p)<0 for p in v):
            raise ValueError(('negative witness',key,k,[(p,F(p)) for p in v if F(p)<0]))
        if all(polar(v[a],v[b],v[c])>=0 for a,b,c in order):
            leaves+=1;depth=max(depth,k);return
        if k>0:
            # All vertices have equal largest coordinate in an order cone.
            # The restricted Hessian is affine, so PSD at the three vertices
            # implies PSD on the complete triangle.
            fixed=next(i for i in range(3) if v[0][i]==v[1][i]==v[2][i])
            ei,ej=[tuple(int(j==i) for j in range(3)) for i in range(3) if i!=fixed]
            def psd(p):
                a,b,c=polar(p,ei,ei),polar(p,ej,ej),polar(p,ei,ej)
                return a>=0 and b>=0 and a*b>=c*c
            if all(psd(p) for p in v):
                for o in v:
                    def tangent(q):
                        delta=tuple(q[i]-o[i] for i in range(3))
                        return 2*F(o)+polar(o,o,delta)
                    if all(tangent(q)>=0 for q in v):
                        leaves+=1;convex+=1;depth=max(depth,k);return
        if k>=15:raise ValueError(('unresolved cell',key,k,v))
        a,b,c=v;ab,ac,bc=add(a,b),add(a,c),add(b,c)
        for s in [(twice(a),ab,ac),(ab,twice(b),bc),(ac,bc,twice(c)),(ab,ac,bc)]:verify(s,k+1)
    # The six ordering regions tile all nonnegative mass triples. Start from
    # (1,1,1), then add the indicator vector of the two larger coordinates,
    # then the single largest coordinate.
    for a,b,c in permutations(range(3)):
        verify(((1,1,1),tuple(int(i!=a) for i in range(3)),tuple(int(i==c) for i in range(3))),0)
    return nodes,leaves,depth,convex

if __name__=='__main__':
    rows=(P/'two-sharp.tsv').read_text().splitlines()[1:]
    totals=[0,0,0];depths=Counter();freq=convex=0
    for line in rows:
        *key,n=map(int,line.split());freq+=n
        nodes,leaves,dep,cv=prove(tuple(key));convex+=cv;totals[0]+=nodes;totals[1]+=leaves;totals[2]=max(totals[2],dep)
        depths[dep]+=1
    assert freq==32891*153
    print(json.dumps({'distinct_polynomials_or_keys':len(rows),'marked_assignments':freq,'nodes':totals[0],'terminal_cones':totals[1],'convex_cells':convex,'maximum_depth':totals[2],'depth_histogram':depths}))
