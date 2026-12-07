from verify import *
from itertools import permutations

# Independent cycle enumeration by joining the two signed ends of a three-edge path.
def cycles():
 for rows,labels in paths(first,fl,4):
  for j in set(range(10))-set(labels):
   if masks[j]&masks[labels[-1]]:continue
   for k in set(range(10))-set(labels)-{j}:
    if masks[k]&(masks[labels[0]]|masks[j]):continue
    for x in inc[k]:
     if sub(x,rows[-1]) not in inc[j]:continue
     if any(dist(x,y)<3 for y in rows[1:-1]):continue
     if any(add(add(y,z),x)==zero for y,z in combinations(rows,2)):continue
     yield rows+[x],labels+[j,k]

def alloc(f,e):
 for a,b,c,d in permutations(set(range(10))-set(f)-{e}):
  if masks[e]&(masks[a]|masks[b]) or masks[c]&masks[d] or c>d:continue
  yield(a,b,c,d)

@lru_cache(None)
def allowed(x):return frozenset(y for y in D if dist(x,y)>=3)
def forbidden_triples(rows):return {neg(add(x,y)) for x,y in combinations(rows,2)}
def compatible(rows):return set.intersection(*(set(allowed(x)) for x in rows))-forbidden_triples(rows)

def cycle_hosts(L,f,e,al):
 K=set(A)|set(L);data=[]
 specs=[(j,i,(i+1)%5) for i,j in enumerate(f)]+[(e,5,6)]+[(j,i,None) for j,i in zip(al,(5,6,7,7))]
 for j,i,k in specs:
  a,b=[A[t] for t in P[j]];l=L[i];H,C=host(j,l);S={a,b,l}
  if k is not None:S.add(L[k]);C=set()
  if H&K!=S:return 'known roster'
  data.append((H,S,set(C)))
 for (H,S,C),(J,T,B) in combinations(data,2):
  I=H&J
  if len(I)>1:return 'intersection size'
  if I and not I<=S&T:
   if not I<=C&B:return 'intersection short'
   C.intersection_update(I); B.intersection_update(I)
 for H,S,C in data:
  if any(sec(a,l)&H and not (a in S and l in S) for a in A for l in L):return 'foreign known secant'
 must=set().union(*(C for H,S,C in data if len(C)==1))
 if any(must&(H-S-C) for H,S,C in data):return 'forced fourth nonshort'
 if any(sec(x,s)&K for x in must for s in K) or any(sec(x,y)&K or x in sec(y,s) for x,y in combinations(must,2) for s in K):return 'forced fourth cap'
 return 'pass'

def main():
 counts=Counter()
 for a,f in cycles():
  counts['cycles']+=1; free=compatible(a)
  for e in set(range(10))-set(f):
   al=list(alloc(f,e))
   for d in inc[e]:
    counts['edge rows']+=1
    if not al:continue
    counts['edge allocated']+=1
    def examine(kind,b,c,ez,sz):
     counts[kind+' rows']+=1
     L=[x+(1,0) for x in a]+[x+ez for x in b]+[c+sz]
     r=rank(matrix(L));counts[kind+' rank '+str(r)]+=1
     if r in (3,4):
      L=[canon(x) for x in L]
      for t in al:counts[kind+' '+cycle_hosts(L,f,e,t)]+=1
    # all same and cycle=edge
    for x in free:
     y=add(x,d)
     if y not in free or any(add(add(x,y),z)==zero for z in a):continue
     b=[x,y]
     examine('ce same',b,zero,(1,0),(0,1))
     for c in compatible(a+b):examine('all same',b,c,(1,0),(1,0))
    # edge in a distinct quotient direction, normalized start zero
    b=[zero,d]
    for c in free:examine('cs same',b,c,(0,1),(1,0))
    for c in compatible(b):examine('es same',b,c,(0,1),(0,1))
    forbidden={add(x,y) for x in a for y in b}
    for c in D:
     if c not in forbidden:examine('all distinct',b,c,(0,1),(1,1))
 for k,v in sorted(counts.items()):print(k,v,flush=True)
if __name__=='__main__':main()
