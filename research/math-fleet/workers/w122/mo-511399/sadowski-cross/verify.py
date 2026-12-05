"""Independently certify Laurent identities, every large-index cutoff, and finite test outcomes."""
import argparse
from functools import lru_cache
import json
from fractions import Fraction as F
from math import gcd,isqrt,lcm
from pathlib import Path
import numpy as np
from trace import polynomial

ROOT=Path(__file__).resolve().parent
K=2520
SEED=((4,27),(47,274))


# Independent quadratic field representation (u+v sqrt(33))/d, d positive.
def quad(u,v,d=1):
    if d<0:u,v,d=-u,-v,-d
    g=gcd(gcd(abs(u),abs(v)),d)
    return u//g,v//g,d//g

O=quad(0,0)


def plus(a,b):
    u,v,d=a;x,y,e=b
    return quad(e*u+d*x,e*v+d*y,d*e)


def neg(a):return -a[0],-a[1],a[2]


def mul(a,b):
    u,v,d=a;x,y,e=b
    return quad(u*x+33*v*y,u*y+v*x,d*e)


def conj(a):return a[0],-a[1],a[2]


def inv(a):
    u,v,d=a;return quad(u*d,-v*d,u*u-33*v*v)


def upper(a):return F(abs(a[0])+6*abs(a[1]),a[2])


def positive(a):
    u,v,_=a
    return u>0 if v==0 else ((u>=0 or 33*v*v>u*u) if v>0 else (u>0 and u*u>33*v*v))


def rationalsquare(x):
    if x<0:return None
    n=isqrt(x.numerator);d=isqrt(x.denominator)
    return F(n,d) if n*n==x.numerator and d*d==x.denominator else None


def from_pair(a,b):
    den=lcm(a.denominator,b.denominator)
    return quad(int(a*den),int(b*den),den)


def root(p):
    A,B,d=p
    norm=isqrt(A*A-33*B*B)
    assert norm*norm == A*A-33*B*B
    for u in (norm,-norm):
        c=rationalsquare(F(A+u,2*d))
        if c is None:continue
        if c==0:
            b=rationalsquare(F(A,33*d))
            if b is None:continue
        else:b=F(B,2*d)/c
        v=from_pair(c,b)
        if not positive(v):v=neg(v)
        assert positive(v) and mul(v,v)==p
        return v
    raise AssertionError('missing positive leading root')


@lru_cache(None)
def unit(n):
    if n==0:return 1,0
    if n<0:
        a,b=unit(-n);return a,-b
    # Ordinary Pell recurrence, with integer coordinates. Halving only controls depth.
    a,b=unit(n//2)
    c,e=a*a+33*b*b,2*a*b
    return (1057*c+6072*e,184*c+1057*e) if n%2 else (c,e)


@lru_cache(None)
def state(seed,j):
    u0,v0=33*SEED[seed][0]+23,SEED[seed][1]
    u,v=unit(j)
    return (u0*u+33*v0*v-23)//33,u0*v+v0*u


def marks(t,s):
    return [t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
           (16*t*t+20*t+5)*(144*t*t*t+276*t*t+157*t+24)]


def product(t,x):return (x+1)*((12*t+7)*x+1)*((12*t*t+19*t+8)*x+1)


def verify_tail(r,d,s,shift,J,identity):
    p={i:from_pair(*x) for i,x in polynomial(r,d,s,shift).items()}
    n=max(p)
    assert min(p)==-n and n in (6,18) and all(p[-k]==conj(v) for k,v in p.items())
    # Interpolation check: multiplying by z^n gives degree at most 2n, and
    # both this Laurent polynomial and the intended cubic have support [-n,n].
    h=lcm(*(v[2] for v in p.values()))
    table=[(i,a*(h//den),b*(h//den)) for i,(a,b,den) in p.items() if i>0]
    for j in range(2*n+1):
        total=p[0][0]*(h//p[0][2])
        for i,a,b in table:
            u,v=unit(i*j)
            total+=2*(a*u+33*b*v)
        t,_=state(r,j)
        x=marks(*state(d,j+shift))[s]
        assert total==h*product(t,x)
    m=n//2
    coeff={m:root(p[n])}
    # Descending polynomial square-root coefficients, independently reconstructed.
    for i in range(m-1,-1,-1):
        z=p.get(m+i,O)
        for k in coeff:
            if m+i-k in coeff:z=plus(z,neg(mul(coeff[k],coeff[m+i-k])))
        coeff[i]=mul(z,inv(plus(coeff[m],coeff[m])))
    B=dict(coeff)
    for i,b in coeff.items():
        if i:B[-i]=conj(b)
    delta=dict(p)
    for i,u in B.items():
        for k,v in B.items():
            delta[i+k]=plus(delta.get(i+k,O),neg(mul(u,v)))
    delta={k:v for k,v in delta.items() if v!=O}
    assert identity==(not delta and coeff[0][1]==0)
    if identity:
        assert J==0
        assert r!=d and shift==0 and (r,d,s) in ((0,1,2),(1,0,3))
        return
    assert not delta or max(delta)<m
    z_floor=1<<(11*J)
    A=upper(inv(coeff[m]))
    assert z_floor>2*A*sum(upper(u) for k,u in B.items() if k<m)
    Q=lcm(*(u[2] for u in coeff.values()))
    irr=coeff[0][1]*(Q//coeff[0][2])
    assert z_floor>2*A*sum(upper(v) for v in delta.values())*Q*(12*abs(irr)+1)
    if irr==0:
        top=max(delta)
        assert z_floor>upper(inv(delta[top]))*sum(upper(y) for k,y in delta.items() if k<top)


def residue_tables(primes):
    tables=[]
    for p in primes:
        assert p%2 and all(p%f for f in range(2,isqrt(p)+1))
        z=np.arange(p,dtype=np.int64);qr=np.zeros(p,dtype=bool);qr[(z*z)%p]=True
        seeds=[]
        for seed,(t,s) in enumerate(SEED):
            t1,s1=state(seed,1)
            tt=[t%p,t1%p];ss=[s%p,s1%p]
            for k in range(2,K+2):
                tt.append((2114*tt[-1]-tt[-2]+1472)%p)
                ss.append((2114*ss[-1]-ss[-2])%p)
            assert tt[:2]==tt[-2:] and ss[:2]==ss[-2:]
            t=np.array(tt[:K],dtype=np.int64);s=np.array(ss[:K],dtype=np.int64)
            sec=np.stack([t,(4*t+1)%p,((21*t+13-3*s)*((p+1)//2))%p,
                          ((21*t+13+3*s)*((p+1)//2))%p,
                          ((16*t*t+20*t+5)%p)*((((144*t+276)%p)*t%p*t+157*t+24)%p)%p])
            seeds.append((t,sec))
        tables.append((p,qr,seeds))
    return tables


def finite(row,tables):
    r,d,s,shift,J,identity,direct,record=row
    j0=max(0,-shift)
    cand=np.arange(j0,j0+3 if identity else J,dtype=np.int64)
    for p,qr,seeds in tables:
        if len(cand)==0:break
        t=seeds[r][0][cand%K];x=seeds[d][1][s,(cand+shift)%K]
        v=((1+x)*((1+(12*t+7)*x)%p)%p)*((1+((12*t*t+19*t+8)%p)*x)%p)%p
        cand=cand[qr[v]]
    assert len(cand)==direct
    hits=[]
    for J in cand:
        j=int(J);t,ss=state(r,j);x=marks(*state(d,j+shift))[s]
        assert t>0 and x>0
        f=product(t,x)
        if isqrt(f)**2==f:
            original=marks(t,ss)
            hits.append([j,j+shift,original.index(x) if x in original else -1])
    assert record==hits


def main():
    par=argparse.ArgumentParser()
    par.add_argument('file')
    args=par.parse_args()
    raw=json.loads((ROOT/args.file).read_text())
    R=raw['radius'];rows=raw['rows']
    expected={(r,d,s,n) for r in (0,1) for d in (0,1) for s in range(5) for n in range(-R,R+1) if r!=d or n!=0}
    assert len(rows)==len(expected) and set(tuple(z[:4]) for z in rows)==expected
    tabs=residue_tables(json.loads((ROOT/'cross-summary.json').read_text())['primes'])
    for r in rows:
        verify_tail(*r[:6])
        finite(r,tabs)
    print('Verified',len(rows),'Laurent identities by interpolation, all trace cutoffs, all finite pairs, and the two known formula coincidences.')

if __name__=='__main__':main()
