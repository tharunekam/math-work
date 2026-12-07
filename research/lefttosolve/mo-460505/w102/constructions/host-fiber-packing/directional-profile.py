from itertools import product,combinations,permutations
from collections import Counter,defaultdict
P=list(product(range(3),repeat=3)); ix={p:i for i,p in enumerate(P)}; D=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]; F=range(3)
add=[[ix[tuple((x+y)%3 for x,y in zip(a,b))] for b in P] for a in P]
neg=[ix[tuple(-x%3 for x in a)] for a in P]
L=[sorted({sum(1<<ix[tuple((p[i]+a*d[i])%3 for i in F)] for a in F) for p in P}) for d in D]; lines=sum(L,[])
def pts(mask):
 while mask:
  b=mask&-mask;mask^=b;yield b.bit_length()-1
conf=[0]*27
for l in lines:
 for i in pts(l):conf[i]|=l^(1<<i)
caps=[]
def capdfs(mask,avail):
 caps.append(mask)
 for p in pts(avail):
  b=1<<p;avail^=b
  if any((mask>>neg[add[p][q]])&1 for q in pts(mask)):continue
  capdfs(mask|b,avail&~conf[p])
capdfs(0,(1<<27)-1)
assert Counter(c.bit_count() for c in caps)=={0:1,1:27,2:243,3:864,4:1080,5:162,6:27}
# 48 linear maps stabilizing four directions; append 27 translations.
G=[]
for order in permutations(D):
 for signs in product((1,2),repeat=3):
  columns=[tuple(s*x%3 for x in d) for s,d in zip(signs,order)]
  total=tuple(sum(col[i] for col in columns)%3 for i in F)
  if total not in (order[3],tuple(-x%3 for x in order[3])):continue
  a=[ix[tuple(sum(p[j]*columns[j][i] for j in F)%3 for i in F)] for p in P]
  G.append(a)
assert len(G)==48
remaining=set(caps); reps=[]
while remaining:
 c=min(remaining);orbit={sum(1<<add[g[p]][t] for p in pts(c)) for g in G for t in range(27)}
 assert orbit<=remaining
 remaining-=orbit;reps.append((c,len(orbit)))
print('orbits',[(c.bit_count(),n) for c,n in reps],flush=True)
all_profiles=defaultdict(set); nodes=0
for c,sz in reps:
 t=c.bit_count(); A=[l&~c for l in lines]; B=[int(bool(l&c)) for l in lines];
 # line selections may overlap at cap points only. Precompute line compatibility graph.
 allowed=[sum(1<<j for j in range(i+1,36) if not A[i]&A[j]) for i in range(36)]
 prof=set(); cnt=0
 def dfs(av,b,n,seen,overlap):
  global cnt
  cnt+=1;prof.add((tuple(b),tuple(n),overlap.bit_count()))
  for i in pts(av):
   p=lines[i]&c;g=i//9
   b[g]+=B[i];n[g]+=1-B[i]
   dfs(av&allowed[i],b,n,seen|p,overlap|(seen&p))
   b[g]-=B[i];n[g]-=1-B[i]
 dfs((1<<36)-1,[0]*4,[0]*4,0,0);nodes+=cnt;all_profiles[t]|=prof
 print('rep',c,'size',t,'orbit',sz,'nodes',cnt,flush=True)
print('nodes',nodes)
for m in range(1,4):
 out=set()
 for t,prof in all_profiles.items():
  for b,n,o in prof:
   for I in combinations(range(4),m):
    a=sum(b[i] for i in I);x=sum(n[i] for i in I)
    out.add((t,a,x,sum(b)-a,sum(n)-x,o))
 with open(f'directional-py-m{m}.tsv','w') as f:
  for row in sorted(out):print(*row,file=f)
 print('m',m,'profiles',len(out))
