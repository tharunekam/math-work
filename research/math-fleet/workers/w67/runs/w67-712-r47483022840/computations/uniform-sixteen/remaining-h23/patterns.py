import gzip,itertools,json
from pathlib import Path
from math import comb
import constraints as cert
R=Path(__file__).resolve().parent
baseline=cert.build
PATS=[json.loads(l)for l in gzip.open(R/'patterns.jsonl.gz','rt')]
CURRENT=0
def build(profile,subsets):
    ub,eq,M=baseline(profile,subsets)
    p,caps=profile;r=sorted(set(p));m=len(r);counts=[p.count(a)for a in r]
    kinds=[t for t in itertools.combinations_with_replacement(range(m),3)if all(t.count(i)<=counts[i]for i in set(t))]
    n=len(kinds);initial=2*n;cols={};pairs={}
    for a in range(m):
      for b in range(a,m):
        if a==b and counts[a]<2:continue
        pairs[a,b]=counts[a]*counts[b] if a!=b else comb(counts[a],2)
        for k in range(max(0,r[a]+r[b]-23),min(r[a],r[b])+1):
            cols[a,b,k]=initial;initial+=1
    assert initial==len(M)
    for deg,patterns in PATS[CURRENT]:
        a=r.index(deg);first=len(M);M.extend([counts[a]]*(len(patterns)+1));bad=len(M)-1
        eq.append(({j:1 for j in range(first,bad+1)},counts[a]))
        ordinary={n+j:-t.count(a)for j,t in enumerate(kinds)if a in t};ordinary[bad]=1
        ub.append((ordinary,-62*counts[a]))
        sharing={};extra={}
        for idx,pattern in enumerate(patterns,first):
            for partner,k,ct,limit in pattern:
                b=r.index(partner);sharing.setdefault((b,k),{})[idx]=ct
                old=cert.cap(14,23-deg-partner+k)
                extra.setdefault(b,{}).setdefault(idx,0);extra[b][idx]+=ct*(old-limit)
        for (b,k),row in sharing.items():
            x,y=sorted((a,b));row[cols[x,y,k]]=-(1+(a==b));ub.append((row,0))
        for b,row in extra.items():
            x,y=sorted((a,b));double=1+(a==b)
            source=-(counts[a]-1)if a==b else -counts[b]
            for j,t in enumerate(kinds):
                ca=t.count(a);cb=t.count(b)
                coef=ca*(ca-1)//2 if a==b else ca*cb
                coef+=ca*source if a==b else -ca*counts[b]-cb*counts[a]
                if coef:row[n+j]=double*coef
            for k in range(max(0,deg+r[b]-23),min(deg,r[b])+1):
                row[cols[x,y,k]]=-double*cert.cap(14,23-deg-r[b]+k)
            ub.append((row,-double*334*pairs[x,y]))
    return ub,eq,M
