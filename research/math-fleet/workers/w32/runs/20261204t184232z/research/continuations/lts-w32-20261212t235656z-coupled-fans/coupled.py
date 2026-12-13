import math,itertools,random,json
from collections import Counter,defaultdict

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def pw(a,k):
 z=(1,0)
 for _ in range(k):z=mul(z,a)
 return z
def norm(a):return a[0]*a[0]+a[1]*a[1]
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def gp(p):
 for a in range(1,math.isqrt(p)+1):
  b=math.isqrt(p-a*a)
  if b*b+a*a==p:return (b,a)
 raise ValueError(p)
def factors(ps,k):
 v=[(1,0)]
 for p in ps:
  g=gp(p);h=(g[0],-g[1]);v=[mul(z,mul(pw(g,a),pw(h,k-a))) for z in v for a in range(k+1)]
 return v
def candidates(ps,k,r,other):
 return sorted({(z[0]*other,z[1]*other) for g in factors(ps,k) for x in range(-r,r+1) for y in range(-r,r+1) if 0<x*x+y*y<=r*r for z in [mul(g,(x,y))]})
def palette(A,B,M):
 rows=[{norm(sub(a,b)) for b in B} for a in A]; cols=[{norm(sub(a,b)) for a in A} for b in B]; L=set.union(*rows); assert all(l%M==0 for l in L);assert not set(A)&set(B);return dict(n=len(A),K=len(L),minA=min(map(len,rows)),minB=min(map(len,cols)),gcd=math.gcd(*L)//M,R2=str(max(map(norm,A+B))),subperiod=max(map(norm,A+B))<M*M,energy=sum(v*v for v in Counter(norm(sub(a,b)) for a in A for b in B).values()))
def optimize(A0,B0,n,M,seed,steps):
 rng=random.Random(seed);A=rng.sample(A0,n);B=rng.sample(B0,n);initial=palette(A,B,M); C=Counter(norm(sub(a,b)) for a in A for b in B);best=(len(C),A[:],B[:]);accepted=0
 for step in range(steps):
  side=rng.randrange(2); S,T,pool=(A,B,A0) if side==0 else (B,A,B0); i=rng.randrange(n);z=rng.choice(pool)
  if z in S:continue
  old=Counter(norm(sub(S[i],b)) for b in T);new=Counter(norm(sub(z,b)) for b in T);keys=old.keys()|new.keys();delta=sum((C[l]-old[l]+new[l]>0)-(C[l]>0) for l in keys)
  if delta<=0:
   for l in keys:
    C[l]+=new[l]-old[l]
    if C[l]==0:del C[l]
   S[i]=z;accepted+=1
   if len(C)<best[0]:best=(len(C),A[:],B[:])
 _,A,B=best; final=palette(A,B,M);assert final['K']==best[0]
 # Equal individual radii control: permute chosen points inside each radius class without replacement.
 def control(S,pool):
  count=Counter(map(norm,S));d=defaultdict(list)
  for z in pool:d[norm(z)].append(z)
  return [z for q,m in count.items() for z in rng.sample(d[q],m)]
 controls=[palette(control(A,A0),control(B,B0),M) for _ in range(5)]
 return dict(initial=initial,final=final,controls=controls,accepted=accepted,A=A,B=B)
def run():
 out=[]
 for i,(ps,qs,k,r,n,steps) in enumerate([([5],[13],2,3,24,3000),([13],[17],2,4,48,5000),([5],[101],4,4,64,6000),([13,101],[17,109],2,3,80,7000),([29,1009],[37,1013],2,4,128,8000),([5,101],[13,109],4,3,160,10000)]):
  P=math.prod(p**k for p in ps);Q=math.prod(p**k for p in qs);M=P*Q;A0=candidates(ps,k,r,Q);B0=candidates(qs,k,r,P); assert len(A0)>=n and len(B0)>=n and not set(A0)&set(B0)
  v=optimize(A0,B0,n,M,20261212+i,steps); out.append(dict(ps=ps,qs=qs,k=k,r=r,M=str(M),pools=[len(A0),len(B0)],**v));print(i,v['initial']['K'],v['final']['K'],[c['K'] for c in v['controls']],v['final']['minA'],v['final']['minB'],v['final']['gcd'],flush=True)
 with open('coupled-results.json','w') as f:json.dump(out,f,indent=2)
if __name__=='__main__':run()
