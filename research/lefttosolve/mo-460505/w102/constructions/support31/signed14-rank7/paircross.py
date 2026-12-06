import itertools as it,json,collections
F=['1112121','1112212','1121112','1121221','1211111','1211222','1222122','1222211']; a=[1,2,1,2,2,1,2,1]
def norm(v):
 v=tuple(x%3 for x in v); k=next((x for x in v if x),0);return tuple(k*x%3 for x in v)
def plus(v,w,k):return norm(x+k*y for x,y in zip(v,w))
def im(v):return norm(t*sum(int(c)*x for c,x in zip(f,v)) for f,t in zip(F,a))
R=[im(v) for v in [[int(i==j) for i in range(7)] for j in range(7)]+json.load(open('graph14-4.json'))[3][1]]; Rset=set(R)
E={plus(R[i],R[j],k):l for l,(i,j) in enumerate(it.combinations(range(14),2)) for k in (1,2)};assert len(E)==182
P=sorted({norm(v) for v in it.product(range(3),repeat=8) if sum(v)%3==0 and any(v)});I={v:i for i,v in enumerate(P)};X=set(P)-Rset-E.keys();bit=lambda v:1<<I[v];mask=lambda V:sum(bit(v) for v in set(V));
# Any two fixed short sets are caps; when their projective planes are disjoint, a mixed triple
# can only use one point of each set and a residue.
forbid={p:mask(v for r in R for k in (1,2) if (v:=plus(p,r,k)) in X) for p in X}
from functools import reduce
from operator import or_
L=[]
for d in json.load(open('qmissing-roots.json')):
 Q=tuple(map(tuple,d['q'])); U={norm(sum(c*x for c,x in zip(cs,vs)) for vs in zip(*Q[:3])) for cs in it.product(range(3),repeat=3) if any(cs)};assert len(U)==13
 free=sum(all(v[i]==0 for v in U) for i in range(8));m=sum(1<<l for l in {E[v] for v in U&E.keys()});assert m.bit_count()==d['secants'];
 L.append((Q,mask(U),mask(Q),reduce(or_,(forbid[v] for v in Q),0),m,free,d['roots'],d['mvc'][15]))
L=sorted(L,key=lambda x:x[0]);hist=collections.Counter();excluded=[];checked=0;coarse=0
for i,(Q,U,qmask,fq,m,f,n,c) in enumerate(L):
 if c<17:continue # max other cover is 20, so 16+20+13 <=49.
 for j in range(i):
  T,V,tmask,ft,mm,g,nn,cc=L[j]
  if c+cc<37 or f+g>5:continue
  coarse+=1
  if U&V:continue
  miss=(m|mm).bit_count();bound=miss+c+cc
  if miss>13 or bound<=49:continue
  checked+=1
  if fq&tmask:continue
  k=tuple(sorted((n,nn)));hist[k,miss,bound]+=1;excluded.append([i,j,miss,bound])
# Correct the asymmetric skip: candidates with c<17 cannot meet sum>=37 since max=20.
print('Q COUNT',len(L),'COARSE',coarse,'PRE-CAP',checked,'EXCLUDED',len(excluded));print('HIST',sorted(hist.items()))
json.dump(dict(qs=[q for q,*_ in L],excluded=excluded),open('paircross-excluded.json','w'))
