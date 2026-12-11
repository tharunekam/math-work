#!/usr/bin/env python3
"""Research only. Full integer Cartesian palettes, plus valuation-signature witnesses."""
from itertools import product, combinations
from math import gcd, isqrt, prod
from collections import Counter, defaultdict
import hashlib, json

def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def cj(z): return z[0],-z[1]
def norm(z): return z[0]**2+z[1]**2
def gp(z,e):
    v=(1,0)
    for _ in range(e): v=mul(v,z)
    return v
def gprod(zs):
    v=(1,0)
    for z in zs:v=mul(v,z)
    return v
def scale(z,k):return z[0]*k,z[1]*k
def v_p(n,p):
    e=0
    assert n>0
    while n%p==0:n//=p;e+=1
    return e
def local_sig(a,b):
    k,l=a;K,L=b
    if a==b:return ('eq',)
    if k==K or l==L:return None
    return min(l,L)-max(k,K),min(k,K)-max(l,L)
def local_map(mask):
    d={('eq',):(mask[0],mask[0])}
    for a,b in combinations(mask,2):
        s=local_sig(a,b)
        if s is not None:d.setdefault(s,(a,b))
    return d

def global_map(words):
    d={}
    for i,a in enumerate(words):
        for b in words[i:]:
            s=tuple(local_sig(x,y) for x,y in zip(a,b))
            if None not in s:d.setdefault(s,(a,b))
    return d

# Mutually distinct split-prime norms, in this order, shared by both implementations.
CONTEXTS=[((3,2),(2,1)),((4,1),(5,2)),((6,1),(5,4)),((7,2),(6,5)),((8,3),(8,5)),((9,4),(10,1))]
assert len({norm(z) for q in CONTEXTS for z in q})==2*len(CONTEXTS)
assert all(all(norm(z)%d for d in range(2,isqrt(norm(z))+1)) for pair in CONTEXTS for z in pair)
def rows(L,g):
    used=prod(norm(z) for pair in CONTEXTS[:g] for z in pair); result=[];b=0
    while len(result)<L:
        b+=2;P,V=(1,b),(1,-3*b);p,q=norm(P),norm(V)
        if gcd(p,q)==1 and gcd(p*q,used)==1:result.append((P,V));used*=p*q
    return result

def experiment(name,L,m,words,control=False,product_masks=None):
    g=len(words[0]);assert len(set(words))==len(words)
    ctx=CONTEXTS[:g]; rr=rows(L,g)
    F=[]
    for i,(P,V) in enumerate(rr):
        p,q=norm(P),norm(V)
        if control and i%2==0:V=cj(V)
        F.append((scale(V,p),scale(P,q)))
    def context(c):
        return gprod(gprod((gp(U,m+l),gp(cj(U),2*m-k),gp(W,2*m-l),gp(cj(W),m+k))) for (k,l),(U,W) in zip(c,ctx))
    C={c:context(c) for c in words}
    A=[];B=[]; by={}
    for w in range(1<<L):
        z=gprod(F[i][(w>>i)&1] for i in range(L))
        for c in words:
            t=mul(z,C[c]);by[w,c]=t
            (B if w.bit_count()%2 else A).append((w,c,t))
    n=len(A);assert len(B)==n and len({z for _,_,z in A}|{(-z[0],-z[1]) for _,_,z in B})==2*n
    labels=set();sel=set();minpin=n;gg=0
    for w,c,(x,y) in A:
        pin=set()
        for W,C,(X,Y) in B:
            d=(x+X)**2+(y+Y)**2
            assert d>0;labels.add(d);pin.add(d);gg=gcd(gg,d)
            if c==C and (w^W).bit_count()==1:sel.add(d)
        minpin=min(minpin,len(pin))
    sigs=global_map(words)
    if product_masks is not None:
        local=[local_map(M) for M in product_masks]
        assert len(sigs)==prod(map(len,local))
    witness=set();checks=0
    for s,(c,C) in sigs.items():
        for w in range(0,1<<L,2):
            if w.bit_count()%2:continue
            x,y=by[w,c];X,Y=by[w|1,C];d=(x+X)**2+(y+Y)**2
            for j,(U,V) in enumerate(ctx):
                a,b=v_p(d,norm(U))-3*m,v_p(d,norm(V))-3*m
                assert (a+b>=0 if s[j]==('eq',) else (a,b)==s[j])
                checks+=1
            assert d not in witness;witness.add(d)
    assert len(witness)==(1<<(L-2))*len(sigs)
    if not control:
        diffs={tuple(l-k for k,l in c) for c in words}
        assert len(sel)==((1<<L)-1)*len(diffs)
    def digest(S):return hashlib.sha256((''.join(str(x)+'\n' for x in sorted(S))).encode()).hexdigest()
    return dict(name=name,L=L,g=g,m=m,control=control,n=n,K=len(labels),selected=len(sel),signatures=len(sigs),witnesses=len(witness),valuationChecks=checks,minPin=minpin,gcd=str(gg),radiusSquared=str(max(norm(z) for _,_,z in A+B)),paletteSHA256=digest(labels),selectedSHA256=digest(sel),witnessSHA256=digest(witness),rows=rr)

def rect(a,b):return list(product(range(a+1),range(b+1)))
def cfgs():
    for m,g in [(1,4),(2,2),(3,1),(3,2),(4,1)]:
        M=rect(m,m);yield f'square-{m}-{g}',2,m,[M]*g,False
    for a,b,g in [(1,4,2),(2,3,2)]:yield f'rectangle-{a}-{b}-{g}',2,max(a,b),[rect(a,b)]*g,False
    M=[(0,0),(0,1),(1,1)]
    for g in (2,3,4,5):yield f'triangle-{g}',2,1,[M]*g,False
    for g in (2,3):yield f'diagonal-band-{g}',2,3,[[(k,l) for k,l in rect(3,3) if l-k in (0,1)]]*g,False
    yield 'diagonal-4',2,2,[[(k,k) for k in range(3)]]*4,False
    yield 'triangle-control-4',2,1,[M]*4,True
    yield 'band-control-2',2,3,[[(k,l) for k,l in rect(3,3) if l-k in (0,1)]]*2,True

def census():
    masks=0;no_single=0;min_ratio=1;violations=0
    for a,b in [(1,1),(2,2),(3,3),(1,4),(2,3)]:
        M=rect(a,b);assert len(local_map(M))==1+(a+b)*(a+b-1)//2
    P=rect(3,3)
    for z in range(1,1<<len(P)):
        M=[p for i,p in enumerate(P) if z>>i&1];r=len(local_map(M));counts=Counter(l-k for k,l in M);s=sum(v==1 for v in counts.values());masks+=1
        assert r>=len(M)-2*s
        if s==0:
            no_single+=1;assert r>=len(M)
    return dict(exhaustiveMasks=masks,withoutSingletons=no_single)

if __name__=='__main__':
    all=[]
    for name,L,m,Ms,control in cfgs():
        r=experiment(name,L,m,list(product(*Ms)),control,Ms);all.append(r);print(name,r['n'],r['K'],r['selected'],r['signatures'],flush=True)
    for g,m,total in [(5,2,5),(6,1,3)]:
        words=[tuple((k,k) for k in c) for c in product(range(m+1),repeat=g) if sum(c)==total]
        r=experiment(f'correlated-diagonal-{g}-{m}',3,m,words);all.append(r);print(r['name'],r['n'],r['K'],r['selected'],r['signatures'],flush=True)
    summary={'census':census(),'completeEdges':sum(r['n']**2 for r in all),'valuationChecks':sum(r['valuationChecks'] for r in all),'results':all}
    with open('results.json','w') as f:json.dump(summary,f,indent=2);f.write('\n')
