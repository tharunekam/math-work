"""Independent interval proof of the nonconstant binary closure obstruction for C13.
The polynomial is formed from the geometry in Amit (2026), Lemma 4.
"""
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial
from sympy import Poly, Symbol, cyclotomic_poly

SCALE = 10**32

def iadd(a,b):
    return a[0]+b[0], a[1]+b[1]

def ineg(a):
    return -a[1],-a[0]

def iscale(a,n):
    x,y=n*a[0],n*a[1]
    return min(x,y),max(x,y)

def idiv(a,n):
    assert n>0
    return a[0]//n,-(-a[1]//n)

def imul(a,b):
    p=[u*v for u in a for v in b]
    return min(p)//SCALE,-(-max(p)//SCALE)

def cadd(a,b):
    return iadd(a[0],b[0]),iadd(a[1],b[1])

def cmul(a,b):
    return iadd(imul(a[0],b[0]),ineg(imul(a[1],b[1]))),iadd(imul(a[0],b[1]),imul(a[1],b[0]))

def pi_interval():
    def atan_bounds(d):
        x=Fraction(1,d)
        terms=[(-1)**k*x**(2*k+1)/(2*k+1) for k in range(51)]
        endpoints=[sum(terms[:-1]),sum(terms)]
        return min(endpoints),max(endpoints)
    lo,hi=atan_bounds(5)
    a,b=atan_bounds(239)
    lo=(16*lo-4*b)*SCALE
    hi=(16*hi-4*a)*SCALE
    return lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator)

PI=pi_interval()
ZERO=((0,0),(0,0))

@lru_cache(None)
def exp_minus_pi(q):
    """Returns rectangles for exp(-i*pi*q), 0<=q<=1; the pi input is an interval."""
    assert 0<=q<=1
    x=idiv(iscale(PI,q.numerator),q.denominator)
    t=(SCALE,SCALE)
    cosine=(SCALE,SCALE)
    sine=(0,0)
    for k in range(1,101):
        t=idiv(imul(t,x),k)
        if k%2:
            sine=iadd(sine,iscale(t,(-1)**((k-1)//2)))
        else:
            cosine=iadd(cosine,iscale(t,(-1)**(k//2)))
    # Both are Taylor polynomials through order 100 with derivative bound 1.
    assert 4**101*SCALE<factorial(101)
    return iadd(cosine,(-1,1)),ineg(iadd(sine,(-1,1)))

def vadd(a,b):
    return tuple(x+y for x,y in zip(a,b))

def vneg(a):
    return tuple(-x for x in a)

@lru_cache(None)
def ring_data(m):
    t=Symbol('t')
    phi=[int(i) for i in reversed(Poly(cyclotomic_poly(m,t),t).all_coeffs())]
    one=(1,)+(0,)*(len(phi)-2)
    powers=[one]
    for i in range(m):
        v=(0,)+powers[-1]
        powers.append(tuple(a-v[-1]*b for a,b in zip(v[:-1],phi[:-1])))
    assert powers[-1]==one
    return tuple(powers[:-1])

@lru_cache(None)
def twist(m,k,v):
    basis=ring_data(m)
    return tuple(sum(v[j]*basis[(j+k)%m][i] for j in range(len(v))) for i in range(len(v)))

def closure_quotient(mask):
    nu=mask.bit_count()
    m=2*nu
    basis=ring_data(m)
    zero=tuple(0 for _ in basis[0])
    prefix=0
    terms=[]
    for j in range(13):
        c=basis[prefix%m]
        terms.append((nu*j-13*prefix,c if j%2==0 else vneg(c)))
        prefix+=(mask>>j)&1
    lo=min(k for k,_ in terms)
    d=max(k for k,_ in terms)-lo
    # Multiply by (z-omega^inv), then perform one sparse monic division by z^13-omega.
    inv=pow(13,-1,m)
    pol=[zero]*(d+2)
    for k,v in terms:
        j=k-lo
        pol[j]=vadd(pol[j],vneg(twist(m,inv,v)))
        pol[j+1]=vadd(pol[j+1],v)
    assert pol[-1]!=zero
    reduced=[zero]*(len(pol)-13)
    for j in range(len(pol)-1,12,-1):
        reduced[j-13]=pol[j]
        pol[j-13]=vadd(pol[j-13],twist(m,1,pol[j]))
    assert all(p==zero for p in pol[:13])
    removed=0
    while True:
        carry=zero
        q=[]
        for v in reversed(reduced):
            carry=vadd(v,carry)
            q.append(carry)
        if carry!=zero:return nu,reduced,removed
        reduced=list(reversed(q[:-1]))
        assert reduced
        removed+=1

@lru_cache(None)
def embedded(nu,v):
    a=ZERO
    for j,k in enumerate(v):
        if k:
            x,y=exp_minus_pi(Fraction(j,nu))
            a=cadd(a,(iscale(x,k),iscale(y,k)))
    return a

@lru_cache(None)
def box(nu,depth,offset):
    # On this arc cos decreases and -sin decreases, hence corresponding endpoint bounds.
    den=13*nu*2**depth
    a=exp_minus_pi(Fraction(offset,den))
    b=exp_minus_pi(Fraction(offset+1,den))
    return (b[0][0],a[0][1]),(b[1][0],a[1][1])

def passes(coefficients,z):
    val=ZERO
    for c in reversed(coefficients):
        val=cadd(c,cmul(val,z))
    return any(lo>0 or hi<0 for lo,hi in val)

def run():
    depths=Counter()
    powers=Counter()
    sizes=Counter()
    for mask in range(1,2**13-1):
        nu,exact,removed=closure_quotient(mask)
        poly=[embedded(nu,v) for v in exact]
        pieces=[(0,0)]
        while pieces:
            d,k=pieces.pop()
            if passes(poly,box(nu,d,k)):
                depths[d]+=1
            else:
                if d>=12:raise RuntimeError((mask,d,k))
                pieces.extend([(d+1,2*k),(d+1,2*k+1)])
        powers[removed]+=1
        sizes[nu]+=1
    assert sum(sizes.values())==8190
    return {"binary_words":sum(sizes.values()),"scaled_interval_unit":str(SCALE),"number_by_angle_count":dict(sorted(sizes.items())),"removed_zero_angle_multiplicities":dict(sorted(powers.items())),"certified_intervals_by_depth":dict(sorted(depths.items())),"total_certified_intervals":sum(depths.values())}

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    print(json.dumps(run(),indent=2,sort_keys=True))
