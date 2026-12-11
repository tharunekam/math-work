#!/usr/bin/env python3
"""Research-only normalized diagonal context sets; full mixed squared distances."""
from itertools import product
from math import gcd,isqrt,prod,log
import json,hashlib

def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def N(a):return a[0]**2+a[1]**2
def P(a,e):
    z=(1,0)
    for _ in range(e):z=mul(z,a)
    return z
def gp(seq):
    z=(1,0)
    for a in seq:z=mul(z,a)
    return z

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def split(p):
    for x in range(1,isqrt(p)+1):
        y=isqrt(p-x*x)
        if x*x+y*y==p:return x,y
    raise AssertionError(p)
def data(L,g):
    rows=[];used=1;b=0
    while len(rows)<L:
        b+=2;A,B=(1,b),(1,-3*b);p,q=N(A),N(B)
        if gcd(p*q,used)==1 and gcd(p,q)==1:rows.append((A,B));used*=p*q
    ctx=[];p=0
    for j in range(g):
        # Exponentially separated blocks of two split primes.
        lo=10**(1+2*(j%4)) + 100*(j//4)
        p=lo+(1-lo)%4
        pair=[]
        while len(pair)<2:
            if prime(p) and gcd(p,used)==1:pair.append(split(p));used*=p
            p+=4
        ctx.append(tuple(pair))
    return rows,ctx

def val(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e

def run(name,L,m,AA,BB,control=False):
    g=len(AA[0]);rows,ctx=data(L,g);Q=prod(N(u)*N(v) for u,v in ctx)
    F=[(conj(a),b if control and i%2==0 else conj(b)) for i,(a,b) in enumerate(rows)]
    def cp(c):return gp(gp((P(u,k),P(conj(u),m-k),P(v,m-k),P(conj(v),k))) for k,(u,v) in zip(c,ctx))
    CA={c:cp(c) for c in AA};CB={c:cp(c) for c in BB}
    A=[];B=[];by={}
    for w in range(1<<L):
        z=gp(F[i][(w>>i)&1] for i in range(L));odd=w.bit_count()%2;CC=CB if odd else CA
        for c,C in CC.items():
            v=mul(z,C);by[w,c]=v;(B if odd else A).append((w,c,v))
    n=len(A);assert n==len(B) and len({v for _,_,v in A}|{(-v[0],-v[1]) for _,_,v in B})==2*n
    palette=set();sel=set();pinned=n;gg=0;checks=0;fixed_pair=set()
    for w,c,(x,y) in A:
        pin=set()
        for W,C,(X,Y) in B:
            D=(x+X)**2+(y+Y)**2;assert D>0
            palette.add(D);pin.add(D);gg=gcd(gg,D)
            if c==C and (w^W).bit_count()==1:sel.add(D)
            if w==0 and W==1:fixed_pair.add(D)
            # All primes are checked on all actual mixed edges, including controls.
            for j,(u,v) in enumerate(ctx):
                d=abs(c[j]-C[j]);a,b=val(D,N(u)),val(D,N(v))
                assert (a==b==m-d) if d else (a>=m and b>=m)
                checks+=2
        pinned=min(pinned,len(pin))
    sigs={}
    for c in AA:
        for C in BB:
            s=tuple(abs(a-b) for a,b in zip(c,C));sigs.setdefault(s,(c,C))
    witness=set()
    for c,C in sigs.values():
        for w in range(0,1<<L,2):
            if w.bit_count()%2:continue
            x,y=by[w,c];X,Y=by[w|1,C];D=(x+X)**2+(y+Y)**2
            assert D not in witness;witness.add(D)
    assert len(witness)==(1<<(L-2))*len(sigs)
    R=max(N(v) for _,_,v in A+B)
    assert R==Q**m*prod(max(N(a),N(b)) for a,b in rows)
    assert R<Q**(2 if m==1 else 4)
    ratio_log=(log(R)/2-(1 if m==1 else 2)*log(Q))/log(10)
    assert ratio_log<0
    def digest(S):return hashlib.sha256(''.join(str(d)+'\n' for d in sorted(S)).encode()).hexdigest()
    return dict(name=name,L=L,m=m,g=g,control=control,n=n,K=len(palette),selected=len(sel),signatureCount=len(sigs),witnesses=len(witness),fixedPairPalette=len(fixed_pair),minPin=pinned,valuationChecks=checks,gcd=str(gg),contextGcd=str(gcd(gg,Q)),Q=str(Q),radiusSquared=str(R),log10RadiusOverPeriod=ratio_log,primes=[[N(a),N(b)] for a,b in ctx],paletteSHA256=digest(palette))

def cfgs():
    b=lambda g:list(product((0,1),repeat=g))
    M=b(6);yield 'binary-shared',3,1,M,M,False;yield 'binary-shared-control',3,1,M,M,True
    M=b(7);yield 'binary-parity-disjoint',3,1,[c for c in M if sum(c)%2==0],[c for c in M if sum(c)%2==1],False
    yield 'binary-halfspace-disjoint',3,1,[c for c in M if c[0]==0],[c for c in M if c[0]==1],False
    M=[c for c in b(8) if sum(c)==4];yield 'binary-correlated-weight',2,1,M,M,False
    M=[c for c in product(range(3),repeat=4) if sum(c)==4];T=[tuple(x+1 for x in c) for c in M];yield 'ternary-shifted-weight',3,3,M,T,False
    for h,L in [(1,2),(2,3),(3,3),(4,3)]:
        M=[tuple(2*x for x in c)+(1,)*h for c in b(h)];T=[(1,)*h+tuple(2*x for x in c) for c in b(h)]
        yield f'cross-erased-{h}',L,2,M,T,False

if __name__=='__main__':
    res=[]
    for cfg in cfgs():
        r=run(*cfg);res.append(r);print(r['name'],r['n'],r['K'],r['selected'],r['signatureCount'],r['fixedPairPalette'],r['log10RadiusOverPeriod'],flush=True)
    with open('normalized-results.json','w') as f:json.dump({'completeEdges':sum(x['n']**2 for x in res),'valuationChecks':sum(x['valuationChecks'] for x in res),'results':res},f,indent=2);f.write('\n')
