#!/usr/bin/env python3
"""Exact integer verifier; no solver, numerical arithmetic, or imports from discovery."""
import json
from itertools import combinations,product
from math import comb
from collections import Counter
from pathlib import Path

def canonical(v):
 v=tuple(x%3 for x in v); k=next((x for x in v if x),0)
 return tuple(k*x%3 for x in v)
def summ(a,b,f):return canonical(x+f*y for x,y in zip(a,b))
def plane(a,b,c):
 return {canonical((i*x+j*y+k*z for x,y,z in zip(a,b,c))) for i,j,k in product(range(3),repeat=3)}-{(0,)*7}
E=[tuple(1 if i==j else 0 for i in range(7)) for j in range(7)]
forms={}
for name in ('graph4','graph7'):
 for i,(_,f) in enumerate(json.load(open('graph14-'+name[-1]+'.json'))):forms[name,i]=[canonical(x) for x in E+f]
for i,f in enumerate(json.load(open('kernel14.json'))):forms['kernel',i]=[canonical(x) for x in f]
P=[v for v in product(range(3),repeat=7) if next((x for x in v if x),0)==1]
D={}; domain=set(); stats=Counter()
for key,R in forms.items():
 S=set(R)
 if len(S)!=14 or (0,)*7 in S:stats['invalid cap']+=1;continue
 sec={frozenset((i,j)):{summ(R[i],R[j],1),summ(R[i],R[j],2)} for i,j in combinations(range(14),2)}
 T=set.union(*sec.values())
 if T&S:stats['invalid cap']+=1;continue
 # independent reproduction of the earlier full-support inequality
 full=[f for f in P if all(sum(x*y for x,y in zip(f,r))%3 for r in R)]
 scores=sorted((sum(sum(x*y for x,y in zip(f,p))%3==0 for f in full) for p in P if p not in S|T),reverse=True)
 if sum(scores[:17])<8*len(full):stats['prior incidence exclusion']+=1;continue
 stats['retained forms']+=1
 for ix in combinations(range(7,14),2):domain.add((*key,*ix))
 # Build all valid 0,1,2 subsets and all complete residue intersections of triple planes.
 subsets=[tuple(s) for k in range(3) for s in combinations(range(14),k)]
 subsets+=sorted({tuple(i for i,r in enumerate(R) if r in H) for abc in combinations(R,3) for H in [plane(*abc)]})
 assert all(len(s)<=4 for s in subsets)
 D[key]=(subsets,sec,sorted(T))
actual=json.load(open('rank7-14-unresolved.json'));assert domain=={(a,b,*c) for a,b,c,_ in actual};assert len(domain)==len(actual)==1596
cert=json.load(open('full-certificates.json'));seen=set();checked=0;neg=[];coverage=Counter()
for typ,idx,ix,z in cert:
 key=(typ,idx,*ix);assert key in domain and key not in seen;seen.add(key)
 subsets,sec,T=D[typ,idx];m=len(T);assert len(z)==16+m+31 and all(type(v) is int for v in z);assert min(z[16:])>=0
 w=[4]*7+[2 if i in ix else 5 for i in range(7,14)]
 b=[1+3*x for x in w]+[81,170]+[1]*m+[81,17]*14+[comb(81,2),81*17,comb(17,2)]
 rhs=sum(a*b for a,b in zip(z,b));assert rhs<0;neg.append(rhs)
 M={p:z[16+i] for i,p in enumerate(T)};q=z[16+m:]
 for s in subsets:
  hit=set()
  for p in combinations(s,2):hit.update(sec[frozenset(p)])
  base=sum(z[i] for i in s)+sum(M[p] for p in hit)
  for a in range(5-len(s)):
   c=4-len(s)-a
   val=base+a*z[14]+c*z[15]+sum(a*q[2*i]+c*q[2*i+1] for i in s)+comb(a,2)*q[28]+a*c*q[29]+comb(c,2)*q[30]
   assert val>=0,(key,s,a,c,val);checked+=1
 coverage[typ,idx]+=1
print('FORM COUNTS',dict(stats));print('EXACT CERTIFICATES',len(seen),'COLUMNS',checked,'RHS RANGE',min(neg),max(neg));print('FULLY EXCLUDED FORMS',sum(v==21 for v in coverage.values()),'of',stats['retained forms']);print('REMAINING ASSIGNMENTS',len(domain-seen))
Path('remaining-assignments.json').write_text(json.dumps(sorted(domain-seen),separators=(',',':'))+'\n')
