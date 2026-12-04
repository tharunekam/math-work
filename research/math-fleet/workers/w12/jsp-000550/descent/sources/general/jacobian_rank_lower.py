"""Unconditional rational divisor independence using finite-field quadratic characters."""
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
import json

PAIRS=((1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4))


def coeff(a,b):
    return [9*b*b,16*a*b,0,-50*a*b,0,16*a*b,9*a*a]


def known_points(a,b,H=150):
    ans=[]
    f=coeff(a,b)
    for q in range(1,H+1):
        for t in range(-H,H+1):
            if gcd(q,t)!=1:continue
            v=sum(f[i]*t**i*q**(6-i) for i in range(7))
            if v<0:continue
            z=isqrt(v)
            if z*z==v:ans.append((t,q,z))
    return sorted(ans,key=lambda row:(max(abs(row[0]),row[1]),row[1],row[0]))


def ev(f,t,p):
    a=0
    for c in reversed(f):a=(a*t+c)%p
    return a


def trim(f,p):
    ans=[t%p for t in f]
    while ans and not ans[-1]:ans.pop()
    return ans


def rem(f,g,p):
    a=trim(f,p);g=trim(g,p)
    inv=pow(g[-1],-1,p)
    while len(a)>=len(g):
        j=len(a)-len(g)
        c=a[-1]*inv%p
        for t,b in enumerate(g):a[j+t]=(a[j+t]-b*c)%p
        a=trim(a,p)
    return a


def gcd_degree(f,g,p):
    a,b=trim(f,p),trim(g,p)
    while b:a,b=b,rem(a,b,p)
    return len(a)-1


def power(f,v,e,p):
    def mul(x,y):
        a=[0]*(len(x)+len(y)-1)
        for i,u in enumerate(x):
            for j,v in enumerate(y):a[i+j]+=u*v
        return rem(a,f,p)
    r=[1]
    while e:
        if e%2:r=mul(r,v)
        v=mul(v,v);e//=2
    return r


def irreducible(f,p):
    if f[-1]%p==0:return False
    if power(f,[0,1],p**6,p)!=[0,1]:return False
    for e in (2,3):
        r=power(f,[0,1],p**e,p)+[0,0]
        r[1]-=1
        if gcd_degree(f,r,p)!=0:return False
    return True


def add_row(basis,row):
    mask=row
    for i,v in sorted(basis.items()):
        if mask>>i&1:mask^=v
    if not mask:return False
    i=(mask&-mask).bit_length()-1
    basis[i]=mask
    return True


def primes(H):
    return [p for p in range(5,H+1) if all(p%i for i in range(2,isqrt(p)+1))]


def run(a,b):
    ps=primes(1000);f=coeff(a,b)
    # An irreducible mod-p specialization of the same degree proves
    # irreducibility over Q and excludes all rational nonzero 2-torsion.
    inert=next(p for p in ps if irreducible(f,p))
    pts=known_points(a,b)
    assert pts
    basis={};witness=[]
    for p in ps:
        if f[-1]%p==0 or gcd_degree(f,[i*f[i] for i in range(1,len(f))],p)!=0:continue
        roots=[t for t in range(p) if ev(f,t,p)==0]
        if len(roots)<2:continue
        base=roots[0]
        for other in roots[1:]:
            vals=[(t-base*q)*(t-other*q)%p for t,q,_ in pts]
            if 0 in vals:continue
            row=sum((pow(v,(p-1)//2,p)==p-1)<<j for j,v in enumerate(vals))
            if add_row(basis,row):
                witness.append(dict(prime=p,root_1=base,root_2=other,character_row=row))
    # Independent point columns from the row-reduced echelon pivots.
    pivots=sorted(basis)
    square={}
    for w in witness:
        w['on_selected_points']=sum(((w['character_row']>>i)&1)<<j for j,i in enumerate(pivots))
        add_row(square,w['on_selected_points'])
    assert len(square)==len(pivots)
    return dict(a=a,b=b,irreducible_reduction_prime=inert,point_search_height=150,
                known_point_directions=len(pts),rank_lower_bound=len(pivots),
                selected_points=[list(pts[j]) for j in pivots],character_witnesses=witness)


if __name__=='__main__':
    rows=[]
    for a,b in PAIRS:
        r=run(a,b)
        print(a,b,r['rank_lower_bound'],r['known_point_directions'],r['irreducible_reduction_prime'],flush=True)
        rows.append(r)
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n')
