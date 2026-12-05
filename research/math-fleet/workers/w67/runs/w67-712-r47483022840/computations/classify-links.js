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
def run():
 seed=frommask(6,261091);assert len(seed)==14 and not any(all(t in seed for t in it.combinations(q,3)) for q in it.combinations(range(6),4))
 base=[seed];result={'six_mask':261091,'stages':[]}
 for n,goal,old in [(6,23,14),(7,36,23),(8,54,36),(9,76,54)]:
  reps=[];stats=[];records=[]
  for bn,H in enumerate(base):
   ls,nodes=link_masks(H,n,goal-old);hist=Counter()
   for m in ls:
    K=H|{(i,j,n) for k,(i,j) in enumerate(pairs(n)) if m>>k&1}
    for ind,R in enumerate(reps):
     p=iso(K,R,n+1)
     if p is not None:break
    else:
     ind=len(reps);reps.append(K);p=list(range(n+1))
    hist[ind]+=1;records.append([bn,m,ind,''.join(str(j) for j in p)])
   stats.append({'base':bn,'mask':str(Hmask(H,n)),'links':len(ls),'nodes':nodes,'orbits':dict(hist)})
  result['stages'].append({'n':n,'on_n_plus_one_edges':goal,'bases':stats,'representatives':[str(Hmask(R,n+1)) for R in reps],'extension_maps':records})
  base=reps
 return result
if __name__=='__main__': 
 r=run();print(json.dumps(r,separators=(',',':')))
