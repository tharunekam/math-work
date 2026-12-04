"""Direct coordinates at the exceptional 24-grid and an independent order-11 bound."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import comb,isqrt
import sympy as sp

ZERO=(0,)*8
ONE=(1,)+(0,)*7
X=(0,1)+(0,)*6


def add(a,b):return tuple(i+j for i,j in zip(a,b))
def sub(a,b):return tuple(i-j for i,j in zip(a,b))
def multiply(a,b):
    c=[0]*15
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]+=x*y
    # Phi_24(X)=X^8-X^4+1.
    for k in range(14,7,-1):
        c[k-4]+=c[k];c[k-8]-=c[k]
    return tuple(c[:8])


def inverse(a):
    x=sp.symbols('x')
    f=sp.Poly(sum(c*x**i for i,c in enumerate(a)),x,domain=sp.QQ)
    b=f.invert(sp.Poly(x**8-x**4+1,x,domain=sp.QQ))
    v=tuple(Fraction(b.nth(i)) for i in range(8))
    assert multiply(a,v)==ONE
    return v


def exceptional():
    powers=[ONE]
    for _ in range(24):powers.append(multiply(powers[-1],X))
    assert powers[24]==ONE
    # In the physical range the exceptional polynomial's root is
    # 2cos(11pi/12); the other negative root exceeds -15/8.
    Q=[(powers[11*i%24],powers[-11*i%24]) for i in range(7)]
    old=[sub(add(ONE,ONE),add(a,b)) for a,b in Q]
    assert len(set(old))==7
    def distance(a,b):return multiply(sub(a[0],b[0]),sub(a[1],b[1]))
    sites={}
    for p,q,r in combinations(Q,3):
        # Differences use the common coordinate product 1 at the anchors.
        A,B=sub(q[1],p[1]),sub(q[0],p[0])
        C,D=sub(r[1],p[1]),sub(r[0],p[0])
        h=sub(multiply(A,D),multiply(B,C))
        hi=inverse(h);h2=multiply(h,h)
        for a,b,c in product(old[2:],repeat=3):
            f,g=sub(a,b),sub(a,c)
            u=sub(multiply(D,f),multiply(B,g))
            v=sub(multiply(A,g),multiply(C,f))
            if multiply(sub(u,multiply(h,p[0])),sub(v,multiply(h,p[1])))!=multiply(h2,a):continue
            V=multiply(u,hi),multiply(v,hi)
            if V==(ZERO,ZERO) or multiply(V[0],V[1])==ONE:continue
            spokes={distance(V,z) for z in Q}
            if old[1] in spokes:continue
            fresh=spokes-set(old[1:])
            if len(fresh)<=2:sites[V]=fresh
    edges=0
    for (p,s),(q,t) in combinations(sites.items(),2):
        if len((s|t|{distance(p,q)})-set(old[1:]))<=2:edges+=1
    assert len(sites)==6 and edges==0
    print("24-grid exact Q(zeta_24) noncentral off-circle pins, compatible pairs",len(sites),edges)


def eleven():
    p,w=331,270
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert pow(w,11,p)==1 and w!=1
    pts=[(pow(w,j,p),pow(w,-j,p)) for j in range(11)]
    grid=set(pts); old={(2-a-b)%p for a,b in pts[1:]}
    assert len(old)==5 and not {0,1}&old
    for (a,b),(c,d),(e,f) in combinations(pts,3):
        assert ((a-c)*(b-f)-(a-e)*(b-d))%p
    hist=Counter();hits=0
    for x,y in product(range(p),repeat=2):
        k=sum((x-a)*(y-b)%p in old for a,b in pts)
        if (x,y) in grid:
            hits+=comb(k,3)
        else:
            hist[k]+=1
            assert k<3
    all_axes=[]
    for k in range(11):
        values={tuple(sorted((j,(k-j)%11))) for j in range(7)}
        if len(values)<=4:all_axes.append(k)
    assert all_axes==[5,6,7]
    print("11-grid prime, nongrid old-hit histogram, grid triples",p,dict(sorted(hist.items())),hits)
    print("reflection sums on seven consecutive indices",all_axes)


if __name__=="__main__":
    exceptional()
    eleven()
