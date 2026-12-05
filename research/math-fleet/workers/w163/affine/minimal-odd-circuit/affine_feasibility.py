from itertools import combinations
from collections import defaultdict

def insert(b, x):
    while x:
        p=x.bit_length()-1
        if p in b: x ^= b[p]
        else: b[p]=x; return True
    return False

def rem(b,x):
    while x:
        p=x.bit_length()-1
        if p not in b: return x
        x^=b[p]
    return 0

def gap(S, witness=False):
    S=sorted(S); n=len(S)
    edges=list(combinations(range(n),2)); idx={e:i for i,e in enumerate(edges)}
    groups=defaultdict(list)
    for k,(i,j) in enumerate(edges): groups[S[i]^S[j]].append((i,j,k))
    # Relations in a direction matching: even count, XOR representatives 0 or d.
    circuits=[]
    for d,G in groups.items():
        basis={}
        p=d.bit_length()-1
        for i,j,k in G:
            x=S[i] ^ (d if S[i]>>p&1 else 0)
            v=(x<<1)|1; mask=1<<k
            while v:
                q=v.bit_length()-1
                if q in basis:
                    y,z=basis[q]; v^=y;mask^=z
                else:
                    basis[q]=(v,mask);break
            if not v: circuits.append(mask)
    # Restrict to cycles (even incidence at each vertex).
    cyc=[]; boundary={}
    for mask in circuits:
        v=0;m=mask
        while m:
            bit=m&-m;m^=bit;i,j=edges[bit.bit_length()-1];v^=(1<<i)|(1<<j)
        while v:
            q=v.bit_length()-1
            if q in boundary:
                y,z=boundary[q];v^=y;mask^=z
            else: boundary[q]=(v,mask);break
        if not v:cyc.append(mask)
    if not cyc:return (0,0,None)
    # Triangle differences for equal direction planes.
    planes={};b={}
    for i,j,k in combinations(range(n),3):
        plane=tuple(sorted((S[i]^S[j],S[i]^S[k],S[j]^S[k])))
        m=(1<<idx[i,j])^(1<<idx[i,k])^(1<<idx[j,k])
        if plane in planes:insert(b,m^planes[plane])
        else:planes[plane]=m
    bad=next((m for m in cyc if rem(b,m)),None)
    return (len(cyc),len(b),bad)
