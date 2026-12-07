"""Exact cutoff test through two insertions of the genuine nonlinear rank price."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod


def beta(x, b):
    return factorial(b-1) / prod(x+j for j in range(b))


def physical(k, g, n, b, initial, a, depth):
    @cache
    def go(r, alive):
        nu = g+r
        denom = nu+(1-a)*alive
        birth = go(r-1,alive+1) if r else tuple([Q(1)]+[Q(0)]*depth)
        death = go(r,alive-1) if alive else [0]*(depth+1)
        out=[]
        for h in range(depth+1):
            correction = Q(r,n-r)*alive*out[-1] if h else 0
            out.append((nu*birth[h]+alive*death[h]+correction)/denom)
        return tuple(out)
    return go(b-1,initial+1)


def poly_mul(a,b):
    out=defaultdict(Q)
    for i, x in a.items():
        for j,y in b.items():
            out[tuple(s+t for s,t in zip(i,j))]+=x*y
    return {e:c for e,c in out.items() if c}


def selector_coefficient(n,l):
    return sum((-1)**(l-i)*comb(l,i)*Q(i,n-i) for i in range(l+1))


def beta_cutoff(g,n,b,initial,lam,h):
    a=1-Q(1,lam)
    x=g*lam
    B=b-1
    init=list(range(B,B+initial+1))
    labels=list(range(B))+init
    events=[]
    for j in labels:
        for l in range(1,B+1):
            for donors in combinations([i for i in range(B) if i!=j],l):
                events.append((j,donors,selector_coefficient(n,l)))
    one=(0,)*(h+1)
    def mono(coord,power=1):
        return tuple(power*(i==coord) for i in range(h+1)) if coord is not None else one
    q=mono(h)
    def subtract(p,r,c=1):
        d=defaultdict(Q); d[p]+=1;d[r]-=c
        return dict(d)
    answer=Q(0)
    for seq in product(events,repeat=h):
        pol={one:prod(ev[2] for ev in seq)}
        for j in labels:
            active=[v for v,ev in enumerate(seq) if ev[0]==j]
            donors=[v for v,ev in enumerate(seq) if j in ev[1]]
            V=max(donors,default=None)
            if j in init:
                factor=subtract(mono(max(active,default=None)),q,a)
            elif not active and not donors:
                factor=subtract(one,q)
            elif not active:
                factor=poly_mul({mono(V,lam-1):1},subtract(mono(V),q))
            elif donors and V>=min(active):
                pol={};break
            else:
                factor=poly_mul(subtract(mono(max(active)),q,a),
                                subtract(mono(V,lam-1),mono(min(active),lam-1)))
                factor={e:c*Q(lam,lam-1) for e,c in factor.items()}
            pol=poly_mul(pol,factor)
        # Integrate q and then the event coordinates e^{-v} in reverse order.
        # The simplex denominators are positive even for zero monomial exponents.
        for ex,c in pol.items():
            acc=x+ex[-1]
            val=c/Q(acc)
            for power in reversed(ex[:-1]):
                acc+=power;val/=acc
            answer+=val
    return answer*lam**(b+1+initial+h)/beta(Q(g),b)


if __name__=='__main__':
    count=[0,0,0]
    for b in range(1,5):
        for initial in (0,1,2):
            for g in (1,3):
                for lam in (2,3):
                    k=b+initial
                    n=k+2
                    ref=physical(k,g,n,b,initial,1-Q(1,lam),2)
                    for h in range(3):
                        v=beta_cutoff(g,n,b,initial,lam,h)
                        assert v==ref[h], (b,initial,g,lam,h,v,ref[h])
                        count[h]+=1
    print('Exact comparisons of beta-cutoff event integrals with physical first-event recurrence by degree:',count)
