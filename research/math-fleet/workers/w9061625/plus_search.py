"""Produce order N+1 certificates in the two-coordinate quadratic algebra modulo N."""
import argparse,gzip,json,subprocess,time
from math import gcd,prod
from collections import Counter
from functools import lru_cache
from pathlib import Path
from sympy import isprime
from pratt_search import read,write

def multiply(X,Y,D,N):
    x,y=X;z,w=Y
    return ((x*z+D*y*w)%N,(x*w+y*z)%N)

def qpower(X,k,D,N):
    acc=(1,0)
    while k:
        if k&1:acc=multiply(acc,X,D,N)
        X=multiply(X,X,D,N);k//=2
    return acc

def element(N,fs):
    # Generator of the norm-one subgroup, constructed by a Cayley transform.
    # The certificate verifier only uses the final coordinates and order tests.
    D=2
    while pow(D,(N-1)//2,N)!=N-1:D+=1
    for v in range(1,3000):
        h=(v*v-D)%N
        if gcd(h,N)!=1:continue
        inv=pow(h,-1,N);g=((v*v+D)*inv%N,2*v*inv%N)
        if qpower(g,N+1,D,N)!=(1,0):continue
        for q,e in fs:
            x,y=qpower(g,(N+1)//q,D,N)
            if gcd(N,gcd(x-1,y))!=1:break
        else:return [D,*g]
    raise ArithmeticError(('quadratic generator',N))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('candidates',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--minus',type=Path);ap.add_argument('--timeout',type=float,default=.4)
    ap.add_argument('--lo',type=int,default=2);ap.add_argument('--hi',type=int,default=1000)
    args=ap.parse_args();s=time.monotonic();rows=read(args.candidates)['rows']
    prev=read(args.output) if args.output.exists() else dict(witnesses=[],certificates=[],plus=[])
    W={n:(k,v) for n,k,v in prev['witnesses']};C={p:(a,fs) for p,a,fs in prev['certificates']}
    P={p:(g,fs) for p,g,fs in prev['plus']};bad=set()
    if args.minus:
        m=read(args.minus);C.update({p:(a,fs) for p,a,fs in m['certificates']})
        W.update({n:(k,v) for n,k,v in m['witnesses'] if args.lo<=n<=args.hi})
    @lru_cache(maxsize=20000)
    def factors(v):
        if v==1:return []
        if isprime(v):return [(v,1)]
        try:a=subprocess.run(['factor',str(v)],timeout=args.timeout,capture_output=True,text=True,check=True)
        except subprocess.TimeoutExpired:return None
        qs=list(map(int,a.stdout.split(':')[1].split()))
        assert prod(qs)==v and all(isprime(q) for q in qs)
        return sorted(Counter(qs).items())
    def minus(p):
        if p==2 or p in C:return True
        if p in bad:return False
        fs=factors(p-1)
        if fs is None or not all(minus(q) for q,e in fs):
            bad.add(p);return False
        for a in range(2,min(p,10002)):
            if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q,e in fs):
                C[p]=(a,fs);return True
        raise ArithmeticError(p)
    def snapshot():
        obj=dict(witnesses=[[n,*W[n]] for n in sorted(W)],
                 certificates=[[p,*C[p]] for p in sorted(C)],plus=[[p,*P[p]] for p in sorted(P)])
        write(args.output,obj)
    for n,p,q,ks in rows:
        if not (args.lo<=n<=args.hi) or n in W:continue
        found=[factors(v) for v in (p,q,p-q)]
        if any(f is None for f in found):continue
        common=Counter()
        for f in found:common.update(dict(f))
        if not all(minus(v) for v in common):continue
        for k in ks:
            kfs=factors(k)
            if kfs is None or not all(minus(v) for v,e in kfs):continue
            fs=sorted((common+Counter(dict(kfs))).items());N=k*p*q*(p-q)-1
            assert prod(v**e for v,e in fs)==N+1
            g=element(N,fs);P[N]=(g,fs);W[n]=(k,N);break
        if n%50==0:snapshot()
    snapshot();print('indices',len(W),'quadratic',len(P),'ordinary',len(C),'seconds',round(time.monotonic()-s,1),flush=True)
if __name__=='__main__':main()
