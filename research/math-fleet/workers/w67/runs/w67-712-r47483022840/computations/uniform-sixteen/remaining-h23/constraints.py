"""Necessary orbit-averaged edge and hole marginals at a fixed hole-degree profile."""
from collections import Counter
from itertools import combinations_with_replacement,product
from math import comb
from pathlib import Path
import json
from math import prod
R=Path(__file__).resolve().parent
N,E,H=16,334,23
TAB={int(k):v for k,v in json.loads((R/'base.json').read_text()).items()}
def cap(n,h):
    if n<=7:return (0,0,0,1,3,7,14,23)[n]
    if n==8:return (34,35,36)[min(h,2)]
    if n==9:return (48,50,52,54)[min(h,3)]
    return min(TAB[n][h],*([217]if n==14 and h<=16 else []),10**9)
def planes(n):
    hmax=min(comb(n,3),H);hull=[]
    for i in range(hmax+1):
        while len(hull)>=2:
            u,v=hull[-2:]
            if (cap(n,v)-cap(n,u))*(i-v)>(cap(n,i)-cap(n,v))*(v-u):break
            hull.pop()
        hull.append(i)
    return [(0,1,cap(n,hmax))]+[(cap(n,v)-cap(n,u),v-u,cap(n,v)*(v-u)-(cap(n,v)-cap(n,u))*v)for u,v in zip(hull,hull[1:])if cap(n,v)>cap(n,u)]
PL={k:planes(k)for k in range(4,16)}
def C(n,k):return comb(n,k)if 0<=k<=n else 0
def build(profile,subsets):
    hs,ec=profile;r=sorted(set(hs));m=len(r)
    c=[hs.count(x)for x in r];D=[E-ec[hs.index(x)]for x in r]
    kinds=[]
    for t in combinations_with_replacement(range(m),3):
        z=[t.count(i)for i in range(m)]
        size=prod([C(c[i],z[i])for i in range(m)])
        if size:kinds.append((t,z,int(size)))
    k=len(kinds);lo=[];up=[];eq=[];ub=[];nr=2*k
    occ=[[z[i]for _,z,size in kinds]for i in range(m)]
    def records(w):return {i:a for i,a in enumerate(w)if a}
    def add(row,x,exact=False): (eq if exact else ub).append((row,x))
    for j,(t,z,size)in enumerate(kinds):add({j:1,k+j:1},size)
    add({k+j:1 for j in range(k)},E,True)
    for i in range(m):
        add(records(occ[i]),r[i]*c[i],True)
        add({k+j:-o for j,o in enumerate(occ[i])if o},-D[i]*c[i])
    for i in range(m):
      for j in range(i,m):
        npair=c[i]*c[j] if i!=j else C(c[i],2)
        if not npair:continue
        levels=range(max(0,r[i]+r[j]-H),min(r[i],r[j])+1);cols={v:nr+a for a,v in enumerate(levels)};nr+=len(cols)
        add({a:1 for a in cols.values()},npair,True)
        pair=[z[i]*z[j]if i!=j else C(z[i],2)for _,z,size in kinds]
        q=records(pair);q.update({a:-v for v,a in cols.items()if v});add(q,0,True)
        if i==j:ordinary=[p-(c[i]-1)*o for p,o in zip(pair,occ[i])]
        else:ordinary=[p-c[j]*u-c[i]*v for p,u,v in zip(pair,occ[i],occ[j])]
        q={k+a:z for a,z in enumerate(ordinary)if z}
        q.update({a:-cap(14,H-r[i]-r[j]+v)for v,a in cols.items()})
        add(q,-E*npair)
    if subsets:
      for sub in product(*(range(x+1)for x in c)):
        n=sum(sub)
        if n<4 or n>13:continue
        choices=int(prod([C(x,s)for x,s in zip(c,sub)]))
        hits=[]
        for _,z,size in kinds:
            h=1
            for ci,si,zi in zip(c,sub,z):
                h*=C(ci-zi,si-zi)
                if not h:break
            hits.append(h)
        for p,q,base in PL[n]:
            row={k+j:q*x for j,x in enumerate(hits)if x}
            if p:row.update({j:-p*x for j,x in enumerate(hits)if x})
            add(row,base*choices)
    maxima=[size for _,z,size in kinds]*2
    for i in range(m):
      for j in range(i,m):
        count=c[i]*c[j] if i!=j else C(c[i],2)
        if count:maxima.extend([count]*(min(r[i],r[j])-max(0,r[i]+r[j]-H)+1))
    assert len(maxima)==nr
    return ub,eq,maxima
