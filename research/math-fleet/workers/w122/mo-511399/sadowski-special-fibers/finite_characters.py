"""Finite-field Kummer characters, independently checked against every point and double."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod,isqrt

def add(U,V,A,B,p=0):
    if U is None:return V
    if V is None:return U
    x,y=U;z,w=V
    if x==z:
        inverse_pair=((y+w)%p==0) if p else (y==-w)
        if inverse_pair:return None
        top,bot=3*x*x+2*A*x+B,2*y
    else:top,bot=w-y,z-x
    if p:
        m=top*pow(bot,-1,p)%p;h=(m*m-A-z-x)%p
        return h,(m*(x-h)-y)%p
    m=Q(top,bot);h=m*m-A-z-x
    return h,m*(x-h)-y
def char_map(p,rs):
    assert p>2 and all(p%j for j in range(2,isqrt(p)+1)) and len(set(rs))==3
    A=-sum(rs);B=sum(r*s for r,s in combinations(rs,2));squares={}
    for y in range(p):squares.setdefault(y*y%p,[]).append(y)
    points={None}
    for x in range(p):
        points.update((x,y) for y in squares.get(prod(x-e for e in rs)%p,[]))
    doubles={add(P,P,A,B,p) for P in points}
    assert 4*len(doubles)==len(points)
    answer={}
    for P in points:
        if P is None:answer[P]=0;continue
        x,_=P;k=0
        for j,r in enumerate(rs[:2]):
            w=(x-r)%p if x!=r else prod(r-s for s in rs if s!=r)%p
            assert w
            if w not in squares:k|=1<<j
        answer[P]=k
    assert {P for P in points if answer[P]==0}==doubles
    unseen=set(points);cosets=[]
    while unseen:
        T=next(iter(unseen));S={add(T,P,A,B,p) for P in doubles}
        assert len({answer[U] for U in S})==1;unseen-=S;cosets.append(T)
    assert len(cosets)==4 and len({answer[T] for T in cosets})==4
    for T in cosets:
        for U in cosets:assert answer[add(T,U,A,B,p)]==answer[T]^answer[U]
    return answer

def qmod(x,p):return x.numerator*pow(x.denominator,-1,p)%p

def rank(columns):
    piv={}
    for x in columns:
        while x:
            k=x.bit_length()-1
            if k in piv:x^=piv[k]
            else:piv[k]=x;break
    return len(piv)
