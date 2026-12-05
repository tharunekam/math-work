"""Check positive rays directly and replay all negative junctions with modular roots."""
from functools import lru_cache
from math import gcd
from fractions import Fraction
from collections import deque
import json
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from sympy.ntheory.residue_ntheory import is_quad_residue
from endpoint_graph import live_graph
from ratio_graph import periodic_ratio


@lru_cache(maxsize=None)
def quadratic_remainder(t,p,k):
    return bool(is_quad_residue(t,p**k))


def viable(v,k):
    return any(all(quadratic_remainder((scale*v)%(p**k),p,k) for p in (2,5)) for scale in (2,20))


def negative(r,cap):
    starts,E=live_graph(r)
    starts=set(starts) & set(E)
    ordered=sorted(E);index={s:i for i,s in enumerate(ordered)}
    arcs=[(index[s],index[t]) for s,children in E.items() for t in children]
    graph=coo_matrix(([1]*len(arcs),tuple(zip(*arcs))),shape=(len(E),len(E)))
    _,labels=connected_components(graph,directed=True,connection='strong')
    inbound={}
    P,Q=r.numerator,r.denominator
    for t in E:
        a,f=t;parents=[]
        for b in range(10):
            val=f+P*a-Q*abs(a-b)
            if val%10==0 and (b,val//10) in E:parents.append((b,val//10))
        inbound[t]=parents
    within={s:[v for v in inbound[s] if labels[index[s]]==labels[index[v]]] for s in E}
    frontier=set()
    for join in E:
        for c in within[join]:
            for a in inbound[join]:
                if a[0]!=c[0]:
                    frontier.add((a,c,a[0]-c[0]))
            if join in starts:
                todo=[c];seen=set()
                while todo:
                    z=todo.pop()
                    if z in seen:continue
                    seen.add(z)
                    if z[0]:frontier.add((None,z,-z[0]))
                    else:todo.extend(within[z])
    for k in range(1,cap+1):
        new=set()
        for a,c,v in frontier:
            if not viable(v,k):continue
            before=([None] if a is None else inbound[a]+([None] if a in starts else []))
            for u in before:
                digit=u[0] if u is not None else 0
                for w in within[c]:
                    new.add((u,w,v+10**k*(digit-w[0])))
        frontier=new
        if not frontier:return k
    raise AssertionError('negative case has surviving modular path at certified depth')


def positive(frac, record):
    p,b,s=record
    assert periodic_ratio(p,b)==frac**2
    x=s*(int(p)+Fraction(int(b),10**len(b)-1))
    for prime,prec in [(2,3),(5,1)]:
        n,d=x.numerator,x.denominator
        assert d%prime
        v=0
        while n%prime==0:n//=prime;v+=1
        assert v%2==0
        mod=prime**prec
        assert bool(is_quad_residue((n*pow(d,-1,mod))%mod,mod))


if __name__=='__main__':
    import sys
    sys.setrecursionlimit(200000)
    with open(sys.argv[1]) as f:data=json.load(f)
    counts=[0,0];maximum=0
    for ratio,row in data.items():
        frac=Fraction(ratio)
        if row['result']=='excluded':
            k=negative(frac**2,32)
            maximum=max(maximum,k);counts[0]+=1
        else:
            assert row['result']=='local-witness'
            positive(frac,row['witness']);counts[1]+=1
    print('independent modular replays:',counts[0],'; direct rational local witnesses:',counts[1])
    print('maximum depth to exclude a negative case:',maximum)
