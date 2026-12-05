"""Replay orbit completeness and logarithm gaps using only integer interval bounds."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json,sys
from sympy import factorint
from pell_fibers import records
from long_norm_check import checked_records
from long_pell import large_unit
from flint import fmpz
from short_units import short_unit
from exact_log import convergents
from prescribed_rank import root

K=10**645
H=10**201
def ceil(a,b):return -((-a)//b)
def log_unit(p,q):
    assert q<=p<=2*q
    a,b=p-q,p+q;lo=a*K//b;hi=ceil(a*K,b)
    l2=lo*lo//K;h2=ceil(hi*hi,K);l=lo;h=hi;s=t=0
    for i in range(735):
        s+=2*l//(2*i+1);t+=ceil(2*h,2*i+1);l=l*l2//K;h=ceil(h*h2,K)
    return s,t+3*h
L2=log_unit(2,1)
@lru_cache(maxsize=16000)
def lograt(p,q):
    n=p.bit_length()-q.bit_length()
    if n>=0 and p<q<<n or n<0 and p<<(-n)<q:n-=1
    a,b=(p,q<<n) if n>=0 else (p<<(-n),q)
    l,h=log_unit(a,b)
    if n>=0:return l+n*L2[0],h+n*L2[1]
    return l+n*L2[1],h+n*L2[0]
def logquad(x,y,d):
    assert y>=0
    n=isqrt(d*K*K);assert n*n<d*K*K<(n+1)**2
    return lograt(x*K+y*n,K)[0],lograt(x*K+y*(n+1),K)[1]
def quotient(a,b):
    v=[Fraction(x,y) for x in a for y in b]
    return min(v),max(v)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def combine(a,b):return a[0]+b[0],a[1]+b[1]
def make(abc,op,limit,unit_solver=None,norm_solver=None,log_solver=logquad):
    bits,D,i,j,period=op;a,b=abc[i],abc[j];h=2*a*b;k=b-a;E,F,order=(unit_solver or (large_unit if bits>40000 else short_unit))(D,limit)
    assert period==order and E.bit_length()==bits;umax=int(((fmpz(k)**2*(fmpz(E)+1))//2).isqrt())
    seeds={(k,0)};fs=factorint(k)
    for u,v in (norm_solver or (checked_records if bits>40000 else records))(D,k,fs,umax):
        assert u*u-D*v*v==k*k and 0<v and u<=umax;seeds.update(((u,-v),(u,v)))
    unit=log_solver(E,F,D);lc=lograt(k*k,1)
    ls=[log_solver(u,v,D) if v>=0 else sub(lc,log_solver(u,-v,D)) for u,v in sorted(seeds)]
    return unit,ls,h

def check_gap(first,second,gap,exponent_bound=H):
    E,A,h=first;F,B,hh=second;tau=quotient(E,F)
    options=[]
    low=max(212,len(str(exponent_bound))+10);high_limit=max(280,low+68)
    for p,q in convergents(sum(tau)/2):
        if q>10**high_limit:break
        if q<10**low:continue
        high=max(abs(q*v-p) for v in tau);high=ceil(high.numerator*K,high.denominator)
        if exponent_bound*high<K//1000:options.append((p,q,high))
    offset=lograt(hh,h);d=sha256();mx=0
    for x in A:
        for y in B:
            l,u=quotient(sub(combine(offset,x),y),F);l=l.numerator*K//l.denominator;u=ceil(u.numerator*K,u.denominator)
            for p,q,high in options:
                k=(q*(l+u)+K)//(2*K);ll=q*l-k*K;uu=q*u-k*K
                if ll*uu>0 and 2*max(abs(ll),abs(uu))<=K and min(abs(ll),abs(uu))-exponent_bound*high>K//1000:
                    d.update(f'{p},{q},{k}\n'.encode());mx=max(mx,q);break
            else:raise ArithmeticError('inconclusive gap')
    assert d.hexdigest()==gap['gap_digest'] and mx==int(gap['max_q']) and len(A)*len(B)==gap['pairs']
    return len(A),len(B),d.hexdigest()

def verify(i):
    scan=json.loads((root/f'wide-paired-{i}.json').read_bytes());s=json.loads((root/f'wide-independent-complete-{i}.json').read_bytes());abc=scan['abc'];checks=[];dgr=sha256()
    for j,(z,gap) in enumerate(zip(scan['classes'],s['class_bounds'],strict=True)):
        assert z['squarefree']==gap['squarefree']
        if 'square_leg' in gap:continue
        if 'orbit_obstruction' in gap:
            from verify_orbit_sieve import replay
            assert replay(gap['orbit_obstruction']);continue
        a,b=z['legs'][:2];aa=make(abc,a,scan['limit']);bb=make(abc,b,scan['limit'])
        na,nb,digest=check_gap(aa,bb,gap)
        checks.append([j,na,nb,digest]);dgr.update(bytes.fromhex(digest))
    result=dict(index=i,checked_orbit_pairs=sum(a*b for _,a,b,_ in checks),classes=checks,combined_digest=dgr.hexdigest())
    (root/f'wide-replay-{i}.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print('REPLAY',i,result['checked_orbit_pairs'],flush=True)
if __name__=='__main__':
    for i in map(int,sys.argv[1:]):verify(i)
