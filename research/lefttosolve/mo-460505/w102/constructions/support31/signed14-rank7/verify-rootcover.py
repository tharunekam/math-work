#!/usr/bin/env python3
"""Independent standard-library integer replay; no optimizer or floating point."""
from itertools import product,combinations
from collections import Counter
import json
F=['1112121','1112212','1121112','1121221','1211111','1211222','1222122','1222211']; rel=(1,2,1,2,2,1,2,1)
R7=[tuple(int(x) for x in s) for s in ['1000000','0100000','0010000','0001000','0000100','0000010','0000001','1111000','0012011','0102102','0120210','1002220','1020101','1200012']]; W=(4,4,4,4,4,4,4,2,2,5,5,5,5,5)
def canon(v):
    a=tuple(x%3 for x in v); c=next((x for x in a if x),0);return tuple(c*x%3 for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def combine(u,v,t):return canon(x+t*y for x,y in zip(u,v))
def image(v):return canon(c*sum(int(a)*b for a,b in zip(f,v)) for c,f in zip(rel,F))
P7=[v for v in product(range(3),repeat=7) if next((x for x in v if x),0)==1]
P8=[v for v in product(range(3),repeat=8) if next((x for x in v if x),0)==1 and sum(v)%3==0]
inv={image(v):v for v in P7}; assert set(inv)==set(P8) and len(inv)==1093
R=[image(v) for v in R7]; RS=set(R)
def secants(Q):return {combine(a,b,t) for a,b in combinations(Q,2) for t in (1,2)}
E=secants(R); assert len(E)==182 and not E&RS
X=sorted(set(P8)-RS-E); assert len(X)==897
# Direct block enumeration of all short quadrangles in K4 planes.
Qall={}
for block in combinations(range(8),4):
    U={p for p in P8 if all(x==0 for i,x in enumerate(p) if i not in block)}; assert len(U)==13
    for Q in combinations(sorted(U&set(X)),4):
        if not secants(Q)&set(Q):Qall[Q]=U
assert len(Qall)==154
profiles=json.load(open('profiles-cert.json')); group=profiles['group']; maps=[]
for perm,sign in group:
    def transform(p):
        v=inv[p]; w=[0]*7
        for i in range(7):w[perm[i]]=v[i]*sign[i]%3
        return image(w)
    m={p:transform(p) for p in P8};assert len(set(m.values()))==1093
    assert {m[p] for p in R}==RS and all(W[R.index(m[p])]==W[i] for i,p in enumerate(R))
    assert all(p.count(0)==m[p].count(0) for p in P8)
    maps.append(m)
reps={}; seen=set()
for Q in sorted(Qall):
    if Q in seen:continue
    O={tuple(sorted(m[p] for p in Q)) for m in maps};assert O<=Qall.keys() and not O&seen
    seen.update(O);reps[Q]=len(O)
assert len(reps)==26 and seen==set(Qall)
profs=[tuple(p) for p in profiles['survivors'] if sum(i*n for i,n in enumerate(p))>=68]; assert len(profs)==7
# Precompute exact hyperplane membership of each eligible point and residue weight.
H={h:{p for p in X if dot(h,inv[p])==0} for h in P7}; rw={h:sum(w for p,w in zip(R7,W) if dot(h,p)==0) for h in P7}
C=json.load(open('rootcover-cert.json')); D=json.load(open('rootcover-all-profiles.json'))
qkey=lambda d:tuple(tuple(p) for p in d['q'])
cover={qkey(d):d for d in C['certificates']}; assert len(cover)==6
cert={(qkey(d),tuple(d['profile'])):d for d in D['certificates']}; surv={(qkey(d),tuple(d['profile'])):d for d in D['survivors']}
assert len(cert)==len(D['certificates']) and len(surv)==len(D['survivors']) and not cert.keys()&surv.keys()
assert cert.keys()|surv.keys()=={(q,p) for q in reps for p in profs}
assert all(d['orbit']==reps[q] for (q,p),d in (cert|surv).items())
count=0;count_simple=0;gaps=[]
for Q,size in reps.items():
    U=Qall[Q]; fixed=R+list(Q);assert not secants(fixed)&set(fixed)
    Y=sorted(set(X)-secants(fixed)-(U-set(Q))); yi={p:i for i,p in enumerate(Y)}; n=len(Y)
    lines=set()
    for r in fixed:
        for p in Y:
            if r==p:continue
            L=tuple(sorted(yi[t] for t in {p,combine(p,r,1),combine(p,r,2)} if t in yi and t!=r))
            if len(L)>1:lines.add(L)
    lines=sorted(lines)
    hc=[tuple(yi[p] for p in H[h] if p in yi) for h in P7]
    lo=[max(0,(24+3*all(dot(h,inv[q])==0 for q in Q)-rw[h]+2)//3) for h in P7]
    hi=[(75-rw[h])//3 for h in P7]
    by_score=[tuple(i for i,p in enumerate(Y) if p.count(0)==j) for j in range(6)]
    rows=[(-1,c) for c in hc]+[(1,c) for c in hc]+[(1,c) for c in lines]+[(1,(i,)) for i in range(n)]
    b=[-x for x in lo]+hi+[1]*(len(lines)+n)
    def exact(d,rr,bb):
        col=[0]*n;total=0; used=set()
        for j,y in d['y']:
            assert type(j)==int and type(y)==int and y>0 and 0<=j<len(rr) and j not in used;used.add(j)
            s,ids=rr[j];total+=bb[j]*y
            for i in ids:col[i]+=s*y
        return total,min(col)
    if Q in cover:
        d=cover[Q];assert d['orbit']==size
        t,m=exact(d,rows,b);assert -t==d['num'] and -m<=d['D'] and -t>17*d['D']
        count_simple+=n
    for p in profs:
        d=cert.get((Q,p))
        if d is None:continue
        rr=rows+[(1,c) for c in by_score]+[(-1,c) for c in by_score];bb=b+list(p)+[-x for x in p]
        t,m=exact(d,rr,bb);assert t==d['gap']<0 and m>=0
        count+=n;gaps.append(-t)
print('K4 DOMAIN',len(Qall),'WEIGHTED ORBITS',len(reps),'SIMPLE CERTS',len(cover),'SIMPLE COLUMNS',count_simple,'DISTINCT QUADRANGLES EXCLUDED',sum(reps[q] for q in cover))
print('PROFILE DOMAIN',len(reps)*len(profs),'CERTS',len(cert),'SURVIVORS',len(surv),'EXACT COLUMNS',count,'STRICT GAPS',min(gaps),max(gaps))
for p in sorted(profs):print('PROFILE',p,'remaining distinct quadrangles',sum(reps[q] for q in reps if (q,p) in surv))
print('EXPANDED CERTS',sum(reps[q] for q,p in cert),'EXPANDED SURVIVORS',sum(reps[q] for q,p in surv),'QUADRANGLES WITH ANY SURVIVOR',sum(reps[q] for q in reps if any((q,p) in surv for p in profs)))
