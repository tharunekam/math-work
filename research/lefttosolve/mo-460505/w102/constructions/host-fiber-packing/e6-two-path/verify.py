from itertools import combinations,product
from collections import Counter
from functools import lru_cache
import json
P=list(combinations(range(5),2)); masks=[sum(1<<i for i in p) for p in P]
D=list(product(range(3),repeat=5)); ix={v:i for i,v in enumerate(D)}
# use tuple-based coordinates, not previous base-three indexing
zero=(0,)*5
add=lambda a,b:tuple((x+y)%3 for x,y in zip(a,b))
neg=lambda a:tuple(-x%3 for x in a)
sub=lambda a,b:add(a,neg(b))
dist=lambda a,b:sum(x!=y for x,y in zip(a,b))
inc=[list(tuple(s[p.index(i)] if i in p else 0 for i in range(5)) for s in product((1,2),repeat=2)) for p in P]
first=[zero,inc[0][0],add(inc[0][0],inc[P.index((2,3))][0])]; fl=[0,P.index((2,3))]

def extend(rows,labels,n):
 if len(rows)==n:
  yield rows,labels;return
 for j,m in enumerate(masks):
  if j in labels or m&masks[labels[-1]]:continue
  for d in inc[j]:
   x=add(rows[-1],d)
   if any(dist(x,y)<3 for y in rows[:-1]):continue
   if any(add(add(y,z),x)==zero for y,z in combinations(rows,2)):continue
   yield from extend(rows+[x],labels+[j],n)

def allocations(labels):
 unused=set(range(10))-set(labels)
 for a,b in product(unused,repeat=2):
  if a==b or masks[a]&masks[labels[0]] or masks[b]&masks[labels[-1]]:continue
  c,d=sorted(unused-{a,b})
  if not masks[c]&masks[d]:yield(a,b,c,d)

def rank(M):
 M=[list(r) for r in M];r=0
 for i in range(len(M[0])):
  p=next((j for j in range(r,len(M)) if M[j][i]),None)
  if p is None:continue
  M[r],M[p]=M[p],M[r]; M[r]=[(x*M[r][i])%3 for x in M[r]]
  for j in range(len(M)):
   if j!=r:
    a=M[j][i];M[j]=[(x-a*y)%3 for x,y in zip(M[j],M[r])]
  r+=1
 return r

def matrix(L):return tuple(tuple(((i==j and i<5)+sum(x[i]*x[j] for x in L))%3 for j in range(7)) for i in range(7))

A=[tuple(int(i==j) for i in range(7)) for j in range(5)]
Z=(0,)*7
@lru_cache(None)
def canon(v):
 return v if next((x for x in v if x),1)==1 else neg(v)
@lru_cache(None)
def sec(a,b):return frozenset((canon(add(a,b)),canon(sub(a,b))))
@lru_cache(None)
def host(j,l):
 i,k=P[j];a,b=A[i],A[k]
 cand=frozenset(canon(add(add(l,sa),sb)) for sa in (a,neg(a)) for sb in (b,neg(b)))
 H=cand|sec(a,b)|sec(a,l)|sec(b,l)|frozenset((a,b,l))
 assert len(H)==13 and len(cand)==4
 return H,cand

# Independent tuple implementation; direct quadruple search, no pair-sum join.
import sys

def paths(rows,labels,n,forbidden=()):
 if len(rows)==n:
  yield rows,labels;return
 for j,m in enumerate(masks):
  if j in labels or j in forbidden or (labels and m&masks[labels[-1]]):continue
  for d in inc[j]:
   x=add(rows[-1],d)
   if any(dist(x,y)<3 for y in rows[:-1]):continue
   if any(add(add(y,z),x)==zero for y,z in combinations(rows,2)):continue
   yield from paths(rows+[x],labels+[j],n,forbidden)

def allocate(f,s):
 from itertools import permutations
 for a,b,c,d in permutations(set(range(10))-set(f)-set(s)):
  if masks[a]&masks[f[0]] or masks[b]&masks[f[-1]]:continue
  if s:
   if masks[c]&masks[s[0]] or masks[d]&masks[s[-1]]:continue
  elif c>d or masks[c]&masks[d]:continue
  yield a,b,c,d

def hosts(L,f,s,al,n):
 K=set(A)|set(L); data=[]
 specs=[(j,i,i+1) for i,j in enumerate(f)]+[(j,n+i,n+i+1) for i,j in enumerate(s)]+[(j,i,None) for j,i in zip(al,(0,n-1,n,7))]
 for j,i,k in specs:
  a,b=[A[t] for t in P[j]];l=L[i];H,C=host(j,l);S={a,b,l}
  if k is not None:S.add(L[k]);C=set()
  if H&K!=S:return 'known roster',None
  data.append((H,S,set(C)))
 for (H,S,C),(J,T,B) in combinations(data,2):
  I=H&J
  if len(I)>1:return 'intersection size',None
  if I and not I<=S&T:
   if not I<=C&B:return 'intersection short',None
   C.intersection_update(I); B.intersection_update(I)
 for H,S,C in data:
  if any(sec(a,l)&H and not (a in S and l in S) for a in A for l in L):return 'foreign known secant',None
 must=set().union(*(C for H,S,C in data if len(C)==1))
 if any(must&(H-S-C) for H,S,C in data):return 'forced fourth nonshort',None
 if any(sec(x,s)&K for x in must for s in K) or any(sec(x,y)&K or x in sec(y,s) for x,y in combinations(must,2) for s in K):return 'forced fourth cap',None
 return 'pass',(data,must)

def ycheck(L,M,data,must):
 K=set(A)|set(L)|must;AL=set(A)|set(L)
 span={(0,)*7}
 for col in zip(*M):span |= {add(x,col) for x in span}|{sub(x,col) for x in span}
 ys=[]
 for y in span:
  if not any(y) or canon(y)!=y or y in AL:continue
  if not any(y[5:]) and sum(bool(v) for v in y[:5])<=3:continue
  if any(sec(y,x)&K for x in K-{y}):continue
  if any((y in H and y not in C) or any(sec(a,y)&H and not(a in S and y in C) for a in A) for H,S,C in data):continue
  ys.append(y)
 if len(ys)<4:return 'Y fewer than four'
 mat=tuple(M[i][j] for i in range(7) for j in range(i,7)); outs={y:tuple(y[i]*y[j]%3 for i in range(7) for j in range(i,7)) for y in ys}
 for yy in combinations(ys,4):
  if all(sum(outs[y][i] for y in yy)%3==v for i,v in enumerate(mat)):return 'Y decomposition exists'
 return 'Y no decomposition'

def main(n):
 counts=Counter()
 for a,f in paths(first,fl,n):
  for b,s in paths([zero],[],8-n,f):
   counts['path']+=1; al=list(allocate(f,s))
   if not al:continue
   counts['path_alloc']+=1
   for kind,starts in [('distinct',[zero]),('same',D)]:
    for x in starts:
     bb=[add(x,y) for y in b]
     if kind=='same' and (any(dist(y,z)<3 for y in a for z in bb) or any(add(add(y,z),w)==zero for y,z,w in combinations(a+bb,3))):continue
     counts[kind+' rows']+=1
     L=[y+(1,0) for y in a]+[y+((1,0) if kind=='same' else (0,1)) for y in bb]
     M=matrix(L);r=rank(M);counts[kind+' rank '+str(r)]+=1
     if r not in (3,4):continue
     L=[canon(y) for y in L]
     for alloc in al:
      status,result=hosts(L,f,s,alloc,n);counts[kind+' '+status]+=1
      if result and n!=4:counts[kind+' '+ycheck(L,M,*result)]+=1
 print('shape',n,8-n,flush=True)
 for k,v in sorted(counts.items()):print(k,v,flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
