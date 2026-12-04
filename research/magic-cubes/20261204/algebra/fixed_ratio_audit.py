"""Independently verify the eighteen identified rank-one fibers, without adding ratios."""
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
import sys
from sympy import primerange,integer_nthroot
from reciprocal_audit import D
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'elliptic'))
from group import plus
# Existing rank-one fibers; (numerator, denominator, positive generator index cap).
CASES=((2,1,2),(3,1,1),(3,2,1),(5,2,2),(5,4,5),(6,5,1),(7,1,1),(7,2,1),
 (8,3,1),(8,5,1),(9,2,1),(9,7,1),(11,3,1),(11,6,1),(11,7,1),(11,8,1),(11,10,1),(12,11,1))

def mod_add(a,b,p):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u:
        if (y+v)%p==0:return None
        slope=3*x*x*pow(2*y,-1,p)%p
    else:slope=(v-y)*pow(u-x,-1,p)%p
    z=(slope*slope-x-u)%p
    return z,(slope*(x-z)-y)%p

def solve(m,n,cap):
    t=F(m,n);k=m**3+n**3
    x,y=(m,n) if (m,n)!=(5,4) else (6,-3)
    G=(F(12*k,x+y),F(36*k*(x-y),x+y))
    w=F(x**3-y**3,k);wp=F(m**3-n**3,k)
    delta=1-wp**2;b=delta.denominator
    assert all(v.denominator==1 for v in G)
    if (m,n)==(5,4):
        assert plus(G,G)==(F(12*k,m+n),F(36*k*(m-n),m+n))
    # Independently rule out all possible index primes.
    gen_height=max(abs(w.numerator),w.denominator)
    ellset=[]
    for ell in primerange(2,50):
        if F(7,6)**(3*ell*ell)>46*gen_height**3:break
        ellset.append(ell)
    cert=[]
    for ell in ellset:
        for p in primerange(5,200):
            if p%3!=2 or not k%p or (p+1)%ell:continue
            gg=tuple(int(v)%p for v in G)
            # Positive cyclic subgroup enumerated directly until the identity.
            s=gg;order=1
            while s is not None:
                s=mod_add(s,gg,p);order+=1
            if ((p+1)//ell)%order:
                cert.append((ell,p,order));break
        else:raise AssertionError('uncertified')
    # The first excluded possible unequal-index pair is (cap+1,cap).
    # Certify that its canonical-height difference already exceeds the required threshold.
    a,c=w.as_integer_ratio()
    for _ in range(3):a,c=D((a,c))
    lower=F(max(abs(a),abs(c)),6)
    assert lower**(3*(2*cap+1))>(216*46*(2*b)**3)**64
    P=None;positive=[]
    for i in range(1,cap+1):
        P=plus(P,G)
        X,Y=P
        u,v=(36*k+Y)/(6*n*X),(36*k-Y)/(6*n*X)
        assert u**3+v**3==1+t**3
        if min(u,v)>0:
            positive.extend([(i,u,v),(-i,v,u)])
    assert not [(i,j) for i,u,v in positive for j,x,y in positive if abs(i)!=abs(j) and 1<u<t and u*y==t]
    # Opposite signs of equal absolute index require sqrt(t) rational.
    if isqrt(m)**2==m and isqrt(n)**2==n:
        q=1+t**3-F(isqrt(m),isqrt(n))**3
        assert not (integer_nthroot(q.numerator,3)[1] and integer_nthroot(q.denominator,3)[1])
    print(f'{m}/{n} cap {cap} positive_indices {[i for i,_,_ in positive]} saturation(ell,p,order) {cert}')
if __name__=='__main__':
    rr=[]
    for row in (ROOT/'global/fixed_t_ranks.log').read_text().splitlines():
        m,n,lo,hi,tors=map(int,row.split())
        if (lo,hi,tors)==(1,1,1):rr.append((m,n))
    assert rr==[(m,n) for m,n,_ in CASES]
    for c in CASES:solve(*c)

