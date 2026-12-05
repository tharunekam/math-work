from itertools import combinations
from collections import Counter
# F27 = F3[a]/(a^3-a-1); integer labels low digit constant.
D=[tuple((i//3**j)%3 for j in range(3)) for i in range(27)]
def enc(x):return sum((v%3)*3**i for i,v in enumerate(x))
add=[[enc([a+b for a,b in zip(x,y)]) for y in D] for x in D]
neg=[enc([-a for a in x]) for x in D]
def mul(x,y):
 p=[0]*5
 for i,a in enumerate(D[x]):
  for j,b in enumerate(D[y]):p[i+j]+=a*b
 for i in (4,3):p[i-3]+=p[i];p[i-2]+=p[i]
 return enc(p[:3])
assert all(len({mul(x,y) for y in range(27)})==27 for x in range(1,27))
# K orbit labels (r,c), r=u mod span(1,a), c=h-u^2/2.
U=range(9); squarehalf=[neg[mul(u,u)] for u in range(27)]
pts=[(h,u) for u in range(27) for h in range(27)]
orb=[(u//9)*27+add[h][neg[squarehalf[u]]] for h,u in pts]
assert Counter(orb)=={i:9 for i in range(81)}
F=set();dirpairs=[set() for i in range(27)]
for i,(h,u) in enumerate(pts):
 for j in range(i+1,729):
  k,v=pts[j]; third=neg[add[u][v]]*27+neg[add[h][k]]
  F.add(tuple(sorted({orb[i],orb[j],orb[third]})))
  if u==v:dirpairs[min(add[h][neg[k]],add[k][neg[h]])].add(tuple(sorted({orb[i],orb[j]})))
print('base edges',Counter(map(len,F)),flush=True)
# exact clique branching with dynamic pair conflicts induced by selected triples.
full=(1<<81)-1
single={e[0] for e in F if len(e)==1};pairs={e for e in F if len(e)==2};triples={e for e in F if len(e)==3 and not any(p in pairs for p in combinations(e,2))}
T=[[] for i in range(81)]
for e in triples:
 for i in e:
  a,b=[j for j in e if j!=i];T[i].append((a,b))

def solve(extra=(),target=12):
 pp=pairs|set(extra); adj=[0]*81
 for a,b in pp:adj[a]|=1<<b;adj[b]|=1<<a
 best=[];nodes=0
 def rec(mask,adj,chosen):
  nonlocal best,nodes
  nodes+=1
  if len(chosen)>len(best):best=chosen[:]
  if len(best)>=target:return
  # greedy coloring of compatibility graph, i.e. partition into conflict cliques
  order=[];bounds=[];left=mask;col=0
  while left:
   col+=1;q=left
   while q:
    bit=q&-q;i=bit.bit_length()-1;order.append(i);bounds.append(col);left^=bit;q&=left&adj[i]
  for i,b in zip(reversed(order),reversed(bounds)):
   if len(chosen)+b<=len(best):return
   bit=1<<i;mask^=bit;nmask=mask&~adj[i]
   if nmask:
    na=adj[:]
    for a,c in T[i]:
     if nmask>>a&1 and nmask>>c&1:na[a]|=1<<c;na[c]|=1<<a
    rec(nmask,na,chosen+[i])
   elif len(chosen)+1>len(best):best=chosen+[i]
   if len(best)>=target:return
 rec(full^sum(1<<i for i in single),adj,[])
 return len(best),nodes,best
print('no infinity restriction',solve(),flush=True)
