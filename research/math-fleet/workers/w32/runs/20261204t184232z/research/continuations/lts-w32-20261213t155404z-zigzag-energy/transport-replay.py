from itertools import product
from collections import Counter
from math import prod, gcd, isqrt
import json
from replay import mul, norm, gamma, choices, sig, UNITS, POOLS

def sub(z,w): return z[0]-w[0],z[1]-w[1]
def conj(z): return z[0],-z[1]
def add(z,w): return z[0]+w[0],z[1]+w[1]

def weights(ps,gs,phases):
    G=(1,0)
    for g in gs:G=mul(G,g)
    ws=[]
    for p,g,u in zip(ps,gs,phases):
        a=mul(mul(G,conj(g)),conj(g))
        assert a[0]%p==a[1]%p==0
        ws.append(mul((a[0]//p,a[1]//p),UNITS[u]))
    return ws

def seed(code):
    ps=POOLS[0]; u,f=choices(2,code)
    gs=[conj(gamma(p)) if flip else gamma(p) for p,flip in zip(ps,f)]
    ws=weights(ps,gs,u); C=[]
    for t in product(product(range(3),range(2)),repeat=2):
        w=tuple(x for i,e in t for x in (i+e,i))
        z=tuple(sum(d*v[j] for d,v in zip(w,ws)) for j in (0,1))
        C.append((z,sum(e for i,e in t)%2,w))
    D=[set(),set()]; good=[]; mult=[]; labels=set(); g=0
    for z,e,w in C:
        signatures=set(); m=0
        for v,f,t in C:
            d=sub(z,v); L=norm(d);D[e^f].add(d)
            if e!=f:
                labels.add(L);g=gcd(g,L)
                if L==7685:signatures.add(sig(w,t));m+=1
        good.append(len(signatures)>=2);mult.append(m)
    assert g==1 and len(D[0])==125 and len(D[1])==100 and not D[0]&D[1]
    return C,D,good,mult,len(labels),max(map(norm,D[0]|D[1]))

def run():
    seeds={code:seed(code) for code in [95,119,479]}
    cases=[([[1100009],[1200061]],[95,95],[0,0]),([[1100009],[1200061]],[479,479],[0,0]),
           ([[1100009],[1000000009]],[95,95],[0,1]),([[1100009],[1000000009]],[479,479],[0,1]),
           ([[1100009,1800017],[10000121,1000000009]],[95,119],[0,3]),
           ([[1100009,1800017],[10000121,1000000009]],[479,479],[0,3])]
    rows=[]
    for blocks,codes,phases in cases:
        P=prod(prod(block) for block in blocks); Q=[prod(block) for block in blocks];gs=[]
        for block in blocks:
            g=(1,0)
            for p in block:
                assert p%4==1 and all(p%d for d in range(2,isqrt(p)+1))
                g=mul(g,gamma(p))
            gs.append(g)
        ws=weights(Q,gs,phases);s,t=[seeds[c] for c in codes]
        assert min(p for block in blocks for p in block)>4*max(s[-1],t[-1])
        A=[];B=[]
        for i,(z,e,_) in enumerate(s[0]):
            for j,(v,f,_) in enumerate(t[0]):
                p=add(mul(z,ws[0]),mul(v,ws[1]));(B if e^f else A).append((p,int(s[2][i])+int(t[2][j]),s[3][i]+t[3][j]))
        n=len(A);assert n==len(B)==648 and len({p for p,_,_ in A+B})==2*n
        L=P*7685;L0=P*32045;K=set(); ma=[]; mb=[0]*n;ba=[];bb=[0]*n;g=0;ps=sum(blocks,[]);div=[False]*len(ps);nd=div.copy()
        for z,_,m in A:
            a=b=0
            for j,(v,_,_) in enumerate(B):
                k=norm(sub(z,v));K.add(k)
                if g!=1:g=gcd(g,k)
                if k==L:a+=1;mb[j]+=1
                if k==L0:b+=1;bb[j]+=1
                for h,p in enumerate(ps):
                    if not(div[h] and nd[h]):
                        if k%p:nd[h]=True
                        else:div[h]=True
            assert a>=m;ma.append(a);ba.append(b)
        assert all(m>=t[2] for m,t in zip(mb,B)) and g==1 and all(div+nd) and min(ba+bb)>=4
        R=max(norm(p) for p,_,_ in A+B);assert R<P*P
        formal=set();vectors=set()
        for e in [0,1]:
            for z in s[1][e]:
                for v in t[1][1-e]:
                    formal.add((norm(z)+norm(v),mul(z,conj(v))))
                    vectors.add(norm(add(mul(z,ws[0]),mul(v,ws[1]))))
        assert vectors==K
        rows.append(dict(blocks=blocks,codes=codes,phases=phases,n=n,K=len(K),formal_K=len(formal),maxR2=str(R),P=str(P),localK=[s[4],t[4]],localDiameter2=[str(s[-1]),str(t[-1])],seed_good=[sum(s[2]),sum(t[2])],A_good_blocks=dict(Counter(x[1] for x in A)),B_good_blocks=dict(Counter(x[1] for x in B)),A_exception_multiplicity=dict(Counter(ma)),B_exception_multiplicity=dict(Counter(mb)),base_min=min(ba+bb),edges=n*n))
    return rows
if __name__=='__main__':print(json.dumps(run(),indent=2))
