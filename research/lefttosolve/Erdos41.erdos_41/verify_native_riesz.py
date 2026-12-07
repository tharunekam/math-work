"""Exact Gaussian-integer verification of the angular Riesz identities."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
import json
import random

# Gaussian integers are pairs, including the imaginary part in every product.
def add(a,b): return (a[0]+b[0], a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def scale(c,a): return (c*a[0],c*a[1])
def sq(a): return a[0]**2+a[1]**2
def acc(items):
    x=(0,0)
    for y in items: x=add(x,y)
    return x
def bh(row):
    q=[sum(t) for t in combinations_with_replacement(row,3)]
    return len(q)==len(set(q))
def moment(f,g,b):
    return acc(mul(mul(x,conj(y)),b[u-t]) for t,x in f.items() for u,y in g.items())


def verify():
    rng=random.Random(4012207)
    rows=[[0,1,4,13,32],[0,3,8,26,43,107,161,267],
          [0,6,14,23,47,68,120,252,324]]
    assert all(bh(x) for x in rows)
    sims=0
    for row in rows:
        for _ in range(50):
            # Fourier density is positive by diagonal dominance.
            b=defaultdict(lambda:(0,0))
            for i,a in enumerate(row):
                for x in row[:i]:
                    z=(rng.randrange(-4,5),rng.randrange(-4,5))
                    b[a-x]=z
                    b[x-a]=conj(z)
            mass=1+sum(abs(v[0])+abs(v[1]) for v in b.values())
            b[0]=(mass,0)
            F=sorted(rng.sample(row,rng.randrange(2,len(row)+1)))
            c={x:(rng.randrange(-3,4),rng.randrange(-3,4)) for x in F}
            f2=defaultdict(lambda:(0,0))
            for x in F:
                for y in F: f2[x+y]=add(f2[x+y],mul(c[x],c[y]))
            diag={2*x:mul(c[x],c[x]) for x in F}
            rho=sum(map(sq,c.values()))
            m=sum(sq(v)**2 for v in c.values())
            off={x:acc(mul(b[x-y],c[y]) for y in F if y!=x) for x in F}
            corr=acc(mul(conj(c[x]),off[x]) for x in F)
            diagcorr=acc(scale(sq(c[x]),mul(conj(c[x]),off[x])) for x in F)
            assert corr[1]==0
            assert moment(f2,f2,b)==(mass*(2*rho*rho-m)+4*rho*corr[0]-4*diagcorr[0],0)
            assert moment(f2,diag,b)==add((mass*m,0),scale(2,diagcorr))
            assert moment(diag,diag,b)==(mass*m,0)
            sims+=1
    for j in range(201):
        lam=Fraction(j,1000)
        assert (1-2*lam)/(1-2*lam*lam)>=Fraction(15,23)
        assert Fraction(5,2)/(Fraction(7,2)-lam)<=Fraction(25,33)
    assert Fraction(689,1089)<Fraction(15,23)
    stars=0
    for number in range(1,15):
        base=20*number+11
        row=[base**i+offset for i in range(1,number+1) for offset in [0,2*i-1]]
        assert bh(row)
        gaps={a-b for a in row for b in row}
        assert all(t in gaps for t in range(1,2*number,2))
        stars+=1
    return dict(complex_weighted_covariance_tests=sims, exact_scalar_threshold_checks=201,
                simultaneous_odd_gap_witnesses=stars)


if __name__=="__main__": print(json.dumps(verify(),indent=2,sort_keys=True))
