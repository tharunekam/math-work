"""Exact finite classification on rational rank-one Fermat fibers of the five-term construction."""
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path

from sympy import primerange


def height(w):
    return max(abs(w.numerator),w.denominator)


def duplicate(w):
    return (w**4+18*w*w-27)/(8*w**3)


def uniform_lower_bound():
    for denominator in range(1,7):
        for numerator in range(-6,7):
            if gcd(numerator,denominator)!=1:
                continue
            w=F(numerator,denominator)
            if w in (0,1,-1,3,-3):
                continue
            assert F(height(duplicate(w)),6)>=F(7,6)**4


def fermat_lower_bound():
    # H(w)<21 and w=(u³-v³)/(u³+v³) imply |u|,|v|≤3.
    heights=set()
    for a in range(-3,4):
        for b in range(-3,4):
            if not a*b or gcd(a,b)!=1 or a**3+b**3==0:
                continue
            w=abs(F(a**3-b**3,a**3+b**3))
            if height(w)<21 and w not in (0,1,3):
                heights.add(w)
    assert heights=={F(7,9),F(9,7),F(13,14),F(14,13)}
    for w in heights:
        for _ in range(3):
            w=duplicate(w)
        assert F(height(w),6)>=F(7,2)**64
    # 2 log 6 + log 2 + (log 9936)/3 < 6 log(7/2).
    assert 72**3*9936<F(7,2)**18


def add(P,Q,p=None):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    u,v=Q
    if x==u:
        inverse_pair = (y+v)%p==0 if p else y+v==0
        if inverse_pair:
            return None
        top,bottom=3*x*x,2*y
    else:
        top,bottom=v-y,u-x
    slope=top*pow(bottom,-1,p)%p if p else F(top,bottom)
    r=slope*slope-x-u
    s=slope*(x-r)-y
    return (r%p,s%p) if p else (r,s)


def multiple(k,P,p):
    value=None
    while k:
        if k&1:
            value=add(value,P,p)
        P=add(P,P,p)
        k//=2
    return value


def primitive_certificates(k,P,w):
    max_index=0
    while F(7,6)**(3*(max_index+1)**2)<=46*height(w)**3:
        max_index+=1
    cert={}
    for ell in primerange(2,max_index+1):
        for p in primerange(5,5000):
            if p%3!=2 or (p+1)%ell or k%p==0:
                continue
            if multiple((p+1)//ell,(P[0]%p,P[1]%p),p) is not None:
                cert[ell]=p
                break
        else:
            return max_index, None
    return max_index,cert


def distinct_index_bound(w,delta):
    wd=w
    k=3
    for _ in range(k):
        wd=duplicate(wd)
    lower=F(height(wd)**3,216)
    assert lower>1
    right=(216*46*(2*delta.denominator)**3)**(4**k)
    L=1
    while lower**L<=right:
        L+=1
    return L//2


def root3_coordinates(P,k):
    x,y=P
    return F(36*k+y,6*x),F(36*k-y,6*x)


def solve(m,n):
    k=m**3+n**3
    t=F(m,n)
    w=F(m**3-n**3,k)
    delta=1-w*w
    P=(12*k//(m+n),36*k*(m-n)//(m+n))
    assert P[1]**2==P[0]**3-432*k*k
    generator_w=w
    if (m,n)==(5,4):
        generator=(756,20412)
        assert add(generator,generator)==P
        P=generator
        x,y=root3_coordinates(P,k)
        generator_w=(x**3-y**3)/k
        assert (x,y,generator_w)==(6,-3,F(9,7))
    index_cap,cert=primitive_certificates(k,P,generator_w)
    if cert is None:
        return f"t={t} index_cap={index_cap} unresolved_saturation"
    nmax=distinct_index_bound(generator_w,delta)
    value=None
    positive=[]
    for i in range(1,nmax+1):
        value=add(value,P)
        x,y=root3_coordinates(value,k)
        assert x**3+y**3==k
        if min(x,y)>0:
            positive.extend([(i,x/n,y/n),(-i,y/n,x/n)])
    hits=[]
    for i,x,y in positive:
        for j,u,v in positive:
            if abs(i)==abs(j) or x*v!=t or not (1<x<t):
                continue
            hits.append((i,j,[y/t,F(1),x,u*x]))
    if isqrt(m)**2==m and isqrt(n)**2==n:
        from sympy import integer_nthroot
        x=F(isqrt(m),isqrt(n))
        third=1+t**3-x**3
        ya,a=integer_nthroot(third.numerator,3)
        yb,b=integer_nthroot(third.denominator,3)
        if a and b:
            y=F(int(ya),int(yb))
            hits.append(("equal","negative",[y/t,F(1),x,x*y]))
    return f"t={t} index_cap={index_cap} witnesses={cert} abs_index_bound={nmax} four_term_progressions={hits}"


if __name__=='__main__':
    uniform_lower_bound()
    fermat_lower_bound()
    print("Uniform lower bound verified for all primitive rational ordinates of height at most six.")
    for row in Path(__file__).with_name("fixed_t_ranks.log").read_text().splitlines():
        m,n,lo,hi,tors=map(int,row.split())
        if (lo,hi,tors)==(1,1,1):
            print(solve(m,n))
