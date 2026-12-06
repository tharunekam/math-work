from math import gcd
from collections import Counter,defaultdict
import json

def field(n):
 Q=1<<n;M=Q-1
 for p in range(Q|1,2*Q,2):
  E=[];L=[-1]*Q;x=1
  while L[x]<0:
   L[x]=len(E);E.append(x);x<<=1
   if x&Q:x^=p
   if not x:break
  if len(E)==M and x==1:return p,E,L
 raise ValueError(n)

def run(n):
 p,E,L=field(n);Q=1<<n;M=Q-1
 def div(a,b):return E[(L[a]-L[b])%M] if a else 0
 def pw(a,d):return E[L[a]*d%M] if a else 0
 byorder=defaultdict(list)
 for x in range(2,Q,2):
  t=div(x,x^1);e=M//gcd(L[t],M);byorder[e].append(x)
 assert sum(map(len,byorder.values()))==Q//2-1
 C=Counter();examples=[]
 for d in range(1,M):
  if gcd(d,M)!=1:continue
  C['units']+=1
  f=[pw(x,d) for x in range(Q)]
  D=[f[x]^f[x^1] for x in range(0,Q,2)]
  actual=Counter(D);isfour=max(actual.values())<=2
  C['at_most_four']+=isfour
  seeds=defaultdict(set);seeds[1].add(0)
  for e,xs in byorder.items():
   if any((d-pow(2,j,e))%e==0 or (d+pow(2,j,e))%e==0 for j in range(n)):
    for x in xs:seeds[D[x//2]].add(x)
  C['seed_pairs']+=sum(map(len,seeds.values()))
  if any(len(xs)>2 for xs in seeds.values()):
   assert not isfour;C['seed_excluded']+=1;continue
  allpairs={b:set(xs) for b,xs in seeds.items()}
  planes=[]
  for b,xs in seeds.items():
   if len(xs)!=2:continue
   x,y=sorted(xs);r=x^y
   plane=(x,x^1,y,y^1)
   assert r not in (0,1) and f[x]^f[x^1]^f[y]^f[y^1]==0
   for a in [r,r^1]:
    bb=div(f[x]^f[x^a],f[a]);w=allpairs.setdefault(bb,set())
    P=[div(u,a) for u in plane]
    for v in P:
     z=v&~1;assert D[z//2]==bb;w.add(z)
    C['generated_pair_occurrences']+=2
   planes.append((x,y))
  C['seed_planes']+=len(planes)
  bad=[(b,sorted(xs)) for b,xs in allpairs.items() if len(xs)>2]
  if bad:
   assert not isfour;C['closure_only_excluded']+=1
   b,xs=bad[0];examples.append({'n':n,'poly':p,'d':d,'b':b,'xs':xs[:3],'seed_planes':planes})
  if isfour:
   four={b for b,k in actual.items() if k==2};parts={}
   for b in four:
    xs=[2*j for j,v in enumerate(D) if v==b];x,y=xs;r=x^y
    bs=frozenset([b,div(f[x]^f[x^r],f[r]),div(f[x]^f[x^(r^1)],f[r^1])])
    assert bs<=four and len(bs) in (1,3)
    if len(bs)==1:assert n%2==0 and b==1
    for z in bs:
     if z in parts:assert parts[z]==bs
     parts[z]=bs
   assert set(parts)==four and (len(four)-(n%2==0))%3==0
   C['four_fibres_partitioned']+=len(four)
 return {'n':n,'poly':p,**C,'examples':examples}

if __name__=='__main__':
 rows=[]
 for n in range(2,13):
  r=run(n);rows.append(r);print(n,{k:v for k,v in r.items() if k!='examples'},flush=True)
 totals=dict(sum((Counter({k:v for k,v in r.items() if isinstance(v,int) and k not in ['n','poly']}) for r in rows),Counter()))
 print('totals',totals,flush=True)
 assert totals=={'units':5032,'at_most_four':793,'seed_pairs':466104,'generated_pair_occurrences':11904,'seed_planes':2976,'four_fibres_partitioned':47820,'seed_excluded':2111,'closure_only_excluded':48}
 open('plane_closure_results.json','w').write(json.dumps(rows,indent=2)+'\n')
