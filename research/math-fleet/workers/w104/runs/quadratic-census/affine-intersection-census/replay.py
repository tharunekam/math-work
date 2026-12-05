from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
import numpy as np
POLY={4:0x13,6:0x43,8:0x11b,10:0x409,12:0x1053,14:0x4443,16:0x1100b,18:0x40081,20:0x100009}
BASE={2:0x7,3:0xb,4:0x13,5:0x25,6:0x43,7:0x83,8:0x11b,9:0x211,10:0x409,11:0x805,12:0x1053,13:0x201b}
def mul_poly(a,b,p):
    q=1<<(p.bit_length()-1); c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a&q:a^=p
    return c
def tables(p):
    q=1<<(p.bit_length()-1); M=q-1
    for g in range(2,q):
        e=[1];x=g
        while x!=1 and len(e)<M:
            e.append(x);x=mul_poly(x,g,p)
        if x==1 and len(e)==M:
            assert len(set(e))==M
            l=np.full(q,-1,dtype=np.int64)
            l[e]=np.arange(M,dtype=np.int64)
            return np.asarray(e,dtype=np.int64),l
    raise ValueError('no primitive element')
def basis_add(B,x):
    while x:
        p=x.bit_length()-1
        if p not in B: B[p]=x; return True
        x^=B[p]
    return False
def residue(B,x):
    for p in sorted(B,reverse=True):
        if x>>p&1:x^=B[p]
    return x
def constraints(cols,c,m):
    B={}
    for x in cols:basis_add(B,x)
    rr=[residue(B,1<<i) for i in range(m)]; off=residue(B,c)
    eq=[]
    for p in range(m):
        if p in B:continue
        mask=sum(1<<i for i,r in enumerate(rr) if r>>p&1)
        assert mask
        eq.append((mask,off>>p&1))
    return 1<<(m-len(B)),eq
def intersection(eqs,m):
    B={}
    for x,b in eqs:
        while x:
            p=x.bit_length()-1
            if p not in B:B[p]=(x,b);break
            u,v=B[p];x^=u;b^=v
        else:
            if b:return 0
    return 1<<(m-len(B))
def exact(m,j):
    Q=1<<m; e,l=tables(BASE[m]); e=e.tolist();l=l.tolist();M=Q-1
    t=1<<(m-j)
    def mul(a,b):return e[(l[a]+l[b])%M] if a and b else 0
    def pow(a,k):return e[l[a]*k%M] if a else 0
    def trace(a):
        v=0
        for _ in range(m):v^=a;a=mul(a,a)
        assert v in (0,1);return v
    n0=next(a for a in range(1,Q) if trace(a)==1)
    prep=[(pow(1<<i,2)^pow(1<<i,t),(1<<i)^pow(1<<i,t)) for i in range(m)]
    groups=defaultdict(list)
    for a in range(Q):
        r=mul(pow(a,t),a^1); c=mul(pow(a,2),n0)^a^1
        k,eq=constraints([v^mul(a,w) for v,w in prep],c,m)
        assert k>=2
        groups[r].append((k,eq))
    assert sum(k-2 for group in groups.values() for k,_ in group)==Q-(1<<gcd(j,m))
    hist=Counter({0:Q*(Q-len(groups))})
    for G in groups.values():
        h=Counter({0:Q})
        for sz in range(1,len(G)+1):
            for subset in combinations(G,sz):
                count=intersection([q for _,eq in subset for q in eq],m)
                if not count:continue
                p=Counter({0:1})
                for k,_ in subset:
                    nxt=Counter()
                    for a,b in p.items():nxt[a+k]+=b;nxt[a]-=b
                    p=nxt
                for a,b in p.items():h[a]+=count*b
        assert min(h.values())>=0 and sum(h.values())==Q
        hist.update(h)
    hist=+hist
    assert sum(hist.values())==Q*Q
    assert sum(k*v for k,v in hist.items())==Q*Q
    return hist
def direct(m,j,tab):
    Q=1<<m; e,l=tab; M=Q*Q-1; d=1+(1<<j)*(Q+1)
    vals=np.r_[0,e[(l[1:]*d)%M]];x=np.arange(M+1)
    return Counter(np.bincount(vals^vals[x^1],minlength=M+1).tolist())
if __name__=='__main__':
    cnt=0
    for m in range(2,11):
        tab=tables(POLY[2*m]);q=1<<m
        for j in range(m):
            h=exact(m,j);d=direct(m,j,tab)
            assert h==d,(m,j,h,d)
            cnt+=1
        print(f'm={m}: {m} complete ambient histograms matched',flush=True)
    print(f'PASS {cnt} independent full-field comparisons',flush=True)
    for m in (11,12,13):
        q=1<<m
        for j in range(1,m):
            if gcd(j,m)!=1:continue
            h=exact(m,j)
            print(f'm={m} j={j} unit={gcd(1+(1<<j)*(q+1),q*q-1)==1} histogram={dict(sorted(h.items()))}',flush=True)
