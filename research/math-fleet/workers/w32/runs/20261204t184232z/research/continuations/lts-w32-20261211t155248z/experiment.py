"""Exact balanced masks, all cross pairs, independent factorized anchor census.
Run: python experiment.py > results.json (seeds.json must be adjacent).
"""
from search import mul,norm,prime,factor,residual
from math import gcd,prod
from collections import Counter,defaultdict
from itertools import product
import json,pathlib,hashlib

def nextprimes(used,n,start=5):
 out=[];p=start
 while len(out)<n:
  if p%4==1 and p not in used and prime(p):out.append(p);used.add(p)
  p+=1
 return out

def digest(K):return hashlib.sha256(('\n'.join(map(str,sorted(K)))+'\n').encode()).hexdigest()

def evaluate(seed,extra,control=False):
 g=seed['g'];P=[tuple(row) for row in seed['P']];C=[tuple(row) if row else None for row in seed.get('common',seed.get('C'))];used=set(sum((list(row) for row in P),[])+sum((list(row) for row in C if row),[]))
 for h in range(g):
  if C[h] is None:C[h]=tuple(nextprimes(used,2))
 # Identical primes in the matched control; reverse just the compensated rows.
 if control:C=[tuple(reversed(row)) if (seed.get('common',seed.get('C')))[h] else row for h,row in enumerate(C)]
 groups=[];columns=[(1,2),(1,3),(2,3)]
 for h in range(g):
  groups.append([P[h],C[h]]+[tuple(nextprimes(used,2,1009)) for _ in range(extra[h])])
 # Each row has three distinct split-prime slots: two selectable, one always active.
 rows=[];idx=[]
 for h,group in enumerate(groups):
  inds=[];u,v=columns[h%3];j=6-u-v
  for pair in group:
   row={u:pair[0],v:pair[1],j:nextprimes(used,1,1009)[0]};inds.append(len(rows));rows.append((row,(u,v)))
  idx.append(inds)
 rows.append((dict(zip((1,2,3),nextprimes(used,3,1009))),None))
 Q=prod(p for row,_ in rows for p in row.values());gauss={p:factor(p) for row,_ in rows for p in row.values()}
 def par(t,h):return sum((t>>i)&1 for i in idx[h])%2
 typesA=[t for t in range(1<<(len(rows)-1)) if all(par(t,h)==0 for h in range(g))];typesB=[t for t in range(1<<(len(rows)-1)) if all(par(t,h)==1 for h in range(g))]
 def point(t,a):
  z=(1,0)
  for i,(row,uv) in enumerate(rows):
   for j,p in row.items():
    x,y=gauss[p]
    if uv and j==uv[(t>>i)&1]:w=(p,0)
    elif (a&j).bit_count()%2:w=(x,-y)
    else:w=(x,y)
    z=mul(z,w)
  return z
 A=[point(t,a) for t in typesA for a in range(4)];B=[point(t,a) for t in typesB for a in range(4)];n=len(A);assert n==len(B) and n==4*2**sum(len(h)-1 for h in idx)
 AX=[((x-1)//2,y//2) for x,y in A];BX=[((-x-1)//2,-y//2) for x,y in B];assert len(set(AX+BX))==2*n
 K=set();G=0;minA=n;minB=n
 for x,y in A:
  pin=set()
  for u,v in B:
   raw=(x+u)**2+(y+v)**2;assert raw%4==0 and raw>0
   d=raw//4;pin.add(d);K.add(d);G=gcd(G,d)
  minA=min(minA,len(pin))
 # Cartesian independent norm replay and exact attained supports.
 K2=set();S=set()
 for u,v in BX:
  pin={(x-u)**2+(y-v)**2 for x,y in AX};minB=min(minB,len(pin));K2.update(pin)
 assert K==K2
 S={gcd(d,Q) for d in K}
 radius=max(norm(z) for z in A+B);assert radius<Q**4
 # Fixed mismatch transversal: one row (first) per group, angular word 0.
 flip=sum(1<<inds[0] for inds in idx);R=[residual(P,s) for s in range(2**g)];anchor=defaultdict(set);witnesses=0
 for t in typesA:
  s=sum(((t>>inds[0])&1)<<h for h,inds in enumerate(idx));F=prod(groups[h][k][(t>>i)&1] for h,inds in enumerate(idx) for k,i in enumerate(inds) if k)
  d=Q*F*R[s];z=point(t,0);w=point(t^flip,0);actual=norm((z[0]+w[0],z[1]+w[1]))//4
  assert d==actual and d in K and d not in anchor[s];anchor[s].add(d)
 # Predict every pair intersection from residual valuations, parity and forced choices, without using labels.
 def val(r,p):
  v=0
  while r%p==0:v+=1;r//=p
  return v,r
 pairs=0;pairEnergy=0;predEnergy=0;nonempty=[];classes=Counter()
 for s in range(2**g):
  r=R[s];tot=[]
  for group in groups:
   for p,q in group[1:]:
    a,r=val(r,p);b,r=val(r,q);tot.append(a+b)
  classes[(r,tuple(tot))]+=1
 for s in range(2**g):
  for t in range(s+1,2**g):
   x,y=R[s],R[t];pred=1
   for h,group in enumerate(groups):
    f=0;psum=0;qsum=0;ok=True
    for p,q in group[1:]:
     a,x=val(x,p);b,x=val(x,q);c,y=val(y,p);d,y=val(y,q)
     if a+b!=c+d or abs(a-c)>1:ok=False;continue
     if a!=c:
      f+=1;psum+=int(a>c);qsum+=int(c>a)
    k=len(group)-1;rem=k-f
    pbit=((s>>h)&1)^(psum%2);qbit=((t>>h)&1)^(qsum%2)
    if not ok or pbit!=qbit or (rem==0 and pbit):pred=0
    elif rem:pred*=2**(rem-1)
   if x!=y:pred=0
   actual=len(anchor[s]&anchor[t]);assert actual==pred,(s,t,actual,pred)
   pairs+=1;pairEnergy+=actual;predEnergy+=pred
   if actual:nonempty.append([s,t,actual])
 # exact counting energy and Cauchy bound
 H=Counter(d for V in anchor.values() for d in V);energy=sum(v*v for v in H.values());assert energy==len(typesA)+2*pairEnergy
 lower=(len(typesA)**2+energy-1)//energy;assert len(H)>=lower
 # Verify no separated transversal (every choice has a common designated prime <= product of maxima).
 sep=0;trans=0
 for tr in product(*(range(len(gp)) for gp in groups)):
  M=prod(max(groups[h][i]) for h,i in enumerate(tr));cmin=min(p for h,gp in enumerate(groups) for i,row in enumerate(gp) if i!=tr[h] for p in row)
  sep+=cmin>M;trans+=1
 assert sep==0
 return dict(g=g,extra=extra,control=control,n=n,K=len(K),Ksha256=digest(K),gcd=G,targetGcd=gcd(G,Q),supports=len(S),minA=minA,minB=minB,rawRadius2=str(radius),Q=str(Q),anchorLabels=len(H),anchorTypes=len(typesA),anchorEnergy=energy,anchorCauchyLower=lower,anchorMaxFiber=max(H.values()),residualClasses=len(classes),intersectionPairs=pairs,nonemptyIntersections=nonempty,transversals=trans,separatedTransversals=sep,completeEdges=n*n,replayEdges=n*n,groups=groups,rows=rows)
if __name__=='__main__':
 root=pathlib.Path(__file__).parent;out=[]
 for name in ('seeds','multiflip-seeds','triple-g5'):
  seeds=json.loads((root/(name+'.json')).read_text())
  if isinstance(seeds,dict):seeds=[seeds]
  for s in seeds:
   g=s['g'];extras=[[0]*g]
   if name=='seeds' and g<=4:extras.append([1]*g if g<=3 else [1,1,0,0])
   if name=='multiflip-seeds' and g<=4:extras.append([1,1]+[0]*(g-2))
   if name=='triple-g5':extras.extend([[0,0,0,1,1],[1,0,0,0,0]])
   for extra in extras:
    for ctl in (False,True):
     v=evaluate(s,extra,ctl);v['seed_file']=name;out.append(v)
 print(json.dumps(out,indent=2))
