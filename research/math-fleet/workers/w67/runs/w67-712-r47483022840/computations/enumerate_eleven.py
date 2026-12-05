import itertools as it, json, time, hashlib
from collections import Counter
def triples(n): return list(it.combinations(range(n),3))
def pairs(n): return list(it.combinations(range(n),2))
def Hmask(H,n): return sum(1<<j for j,t in enumerate(triples(n)) if t in H)
def frommask(n,m):return frozenset(t for j,t in enumerate(triples(n)) if m>>j&1)
def contain(a,b): return all(x in b for x in a)
def counts(H,n):
 p=pairs(n);return [sum(i in t for t in H) for i in range(n)],{a:sum(contain(a,t) for t in H) for a in p}
def inv(H,n):
 ds,co=counts(H,n);return [(ds[x],tuple(sorted((ds[y],co[tuple(sorted((x,y)))]) for y in range(n) if y!=x))) for x in range(n)],co
def iso(H,K,n):
 a,A=inv(H,n);b,B=inv(K,n)
 if sorted(a)!=sorted(b):return None
 order=sorted(range(n),key=lambda i:a.count(a[i]));p=[-1]*n
 def rec(k,avail):
  if k==n:return p[:]
  i=order[k]
  for j in avail:
   if a[i]!=b[j]:continue
   if any(A[tuple(sorted((i,x)))]!=B[tuple(sorted((j,p[x])))] for x in order[:k]):continue
   if any((tuple(sorted((i,x,y))) in H)!=(tuple(sorted((j,p[x],p[y]))) in K) for x,y in it.combinations(order[:k],2)):continue
   p[i]=j
   v=rec(k+1,avail-{j})
   if v is not None:return v
  return None
 return rec(0,set(range(n)))
def link_masks(H,n,want):
 p=pairs(n);c=sorted(H);allp=(1<<len(p))-1;cost=len(p)-want;full=(1<<len(c))-1
 acts=[sum(1<<i for i,a in enumerate(p) if contain(a,t)) for t in c]
 covers=[sum(1<<j for j,b in enumerate(acts) if b>>i&1) for i in range(len(p))]
 def ids(x):
  while x:
   b=x&-x;x-=b;yield b.bit_length()-1
 bins=Counter();found=[]
 def go(U,allowed,sel,rem):
  bins['nodes']+=1
  if allowed.bit_count()<rem:return
  if not U:
   for ext in it.combinations(ids(allowed),rem):found.append(allp^(sel|sum(1<<i for i in ext)))
   return
  if not rem:return
  dg=sorted(((U&covers[i]).bit_count() for i in ids(allowed)),reverse=True)
  if sum(dg[:rem])<U.bit_count():return
  opts=min((acts[i]&allowed for i in ids(U)),key=int.bit_count)
  for i in ids(opts):
   b=1<<i;allowed^=b;go(U&~covers[i],allowed,sel|b,rem-1)
 go(full,allp,0,cost)
 assert len(found)==len(set(found))
 return sorted(found),bins['nodes']

from functools import cache
inv=cache(inv)

def extensions(bases,n,goal):
    reps=[]
    records=[]
    buckets={}
    checks=[]
    for source_i,H in enumerate(bases):
        links,nodes=link_masks(H,n,goal-len(H))
        for m in links:
            K=H|frozenset((i,j,n) for k,(i,j) in enumerate(pairs(n)) if m>>k&1)
            assert len(K)==goal
            key=tuple(sorted(inv(K,n+1)[0]))
            bucket=buckets.setdefault(key,[])
            for j in bucket:
                p=iso(K,reps[j],n+1)
                if p is not None: break
            else:
                j=len(reps); reps.append(K);bucket.append(j);p=list(range(n+1))
            records.append([source_i,m,j,p])
        checks.append([len(links),nodes])
    return reps,{'order':n+1,'size':goal,'sources':[str(Hmask(H,n)) for H in bases],
                 'representatives':[str(Hmask(K,n+1)) for K in reps],
                 'checks':checks,'maps':records}

def investigate():
    eight=[frommask(8,int(m)) for m in ["3716898485156771","30738440985099171","30738491954281379","66767238002621347","27350347158519187","57735883567118771"]]
    nine53,s1=extensions(eight,8,53)
    nine54,s2=extensions(eight,8,54)
    ten,s3=extensions(nine53+nine54,9,75)
    eleven,s4=extensions(ten,10,103)
    return {'stages':[s1,s2,s3,s4]}

if __name__=='__main__':
    print(json.dumps(investigate(),separators=(',',':')))
