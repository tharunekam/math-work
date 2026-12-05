"""Exact negative tilted cutoff tests with a marked physical terminal survivor count."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod


def beta(x,b):
    return factorial(b-1) / prod(x+j for j in range(b))


def physical_prefix(k,m,n,a,stop):
    mass=[Q(1)]
    for j in range(1,stop+1):
        nu=m-j
        alpha=1-a*Q(n,n-k+j)
        flow=[Q(0)] + mass
        out=[Q(0)]*(j+1)
        for q in reversed(range(j+1)):
            den=nu+alpha*q
            out[q]=nu*flow[q]/den
            if q:
                flow[q-1]+=q*flow[q]/den
        mass=out
    return mass


def beta_mark(g,n,a,h,y):
    # Two suffix births, h incoming survivors. Use λ e^{-λs} as the ordinary
    # birth density; its earlier unarrived duration gives a true residual price.
    lam=1/(1-a); N=h+1; alpha=1-a
    price=a*lam/(n-1)
    marked=alpha*y-a
    # Each initial site integrates to a constant + a multiple of e^{(price-1)s}
    # plus q e^{price s}. Store terms as (q exponent, s exponent) pairs.
    one=[(0,Q(0),1/(1-price)),(0,price-1,-price/(1-price)),(1,price,marked)]
    pol={(0,-lam):lam,(1,1-lam):lam*marked}
    for _ in range(N):
        nex=defaultdict(Q)
        for (v,w),coef in pol.items():
            for b,d,c in one:
                nex[v+b,w+d]+=coef*c
        pol=nex
    # Integrate 0<q<e^{-s}<1, avoiding coincident powers by doing q first.
    ans=Q(0)
    for (v,w),coef in pol.items():
        t=g*lam+v
        ans+=coef/(t*(t-w))
    return lam**(N+2)/beta(Q(g),2)*ans


def all_flat_tilted_survivor_formula(k,g,a,y):
    # Marked flat conjugation with unshifted physical y, expressed in p=e^{-T}.
    alpha=1-a
    # (1-p^alpha + alpha y/a * (p^alpha-p)) occurs for each ordinary site.
    pcoef=-alpha*y/a
    acoef=pcoef*-1-1
    pol={Q(0):Q(1)}
    for _ in range(k-1):
        nex=defaultdict(Q)
        for e,c in pol.items():
            nex[e]+=c;nex[e+1]+=pcoef*c;nex[e+alpha]+=acoef*c
        pol=nex
    return sum(c*(Q(1)/(g+e)+(alpha*y-a)/(g+e+alpha)) for e,c in pol.items())/beta(Q(g),k)/alpha**k


if __name__=='__main__':
    count=0; flat=0
    for k in range(2,10):
        for g in (1,2,5):
            for n in (k,k+1,2*k):
                for a in (Q(-1,10),Q(-1,2),Q(-4,5)):
                    pref=physical_prefix(k,k+g,n,a,k-2)
                    full=physical_prefix(k,k+g,n,a,k)
                    for y in (Q(-1,2),Q(0),Q(1,4)):
                        lhs=sum(co*beta_mark(g,n,a,h,y) for h,co in enumerate(pref))
                        rhs=sum(co*(1+y)**s for s,co in enumerate(full))
                        assert lhs==rhs,(k,g,n,a,y,lhs,rhs)
                        count+=1
    for k in range(1,13):
        for g in (1,2,5):
            for a in (Q(-1,10),Q(-1,2),Q(-4,5)):
                @cache
                def flat_chain(j,s,y):
                    hor=k+g-j
                    nxt=flat_chain(j+1,s+1,y) if j<k else (1+y)**s
                    dead=s*flat_chain(j,s-1,y) if s else 0
                    return (hor*nxt+dead)/(hor+(1-a)*s)
                for y in (Q(-1,2),Q(0),Q(1,4)):
                    assert all_flat_tilted_survivor_formula(k,g,a,y)==flat_chain(1,1,y)
                    flat+=1
    print(f'{count} true negative-price marked cutoff comparisons; {flat} fully flat negative marked comparisons; all exact fractions')
