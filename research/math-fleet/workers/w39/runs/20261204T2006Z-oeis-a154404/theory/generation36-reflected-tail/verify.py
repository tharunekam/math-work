from tail_exact import *
from collections import Counter

def check(ws,B):
 W=sum(w for m,w in ws)
 assert len({m%3==0 for m,w in ws})==1
 support={p for m,w in ws for p in factorint(f[m]) if p!=2}
 assert support<=F.keys()
 C=sum(Q(w*len([p for p in support if f[m]%p==0]),W) for m,w in ws)
 short=[];long=[]
 for p,v in F.items():
  l=len(v);d=defaultdict(Q)
  for m,w in ws:
   g=gcd(m,l);q=l//g
   for i in range(q):
    if gcd(i,q)==1:d[v[m*i%l]]+=Q(w,W*phi[q])
  Z=sum(Q(w,W) for m,w in ws if f[m]%p==0)
  assert d[0]==Z and sum(d.values())==1
  V=max((a for r,a in d.items() if r),default=Q(0))
  if p!=5:assert V<=bound(l,ws)
  (short if l<=180 else long).append(V-Z)
 tail=max(bound(p,ws) for p in P);inf=infinite(ws)
 assert max(tail,inf)<=B
 short=sorted(short+[Q(0)]*100,reverse=True)
 long=sorted([max(B,v) for v in long]+[B]*200,reverse=True)
 out=[]
 for s in range(100):
  A=C+sum(short[:s]);k=0
  if A>=3:break
  while A+sum(long[:k+1])<3:k+=1
  out.append([s,k,str(A+sum(long[:k]))])
 return dict(weights=ws,charge=str(C),tail=str(tail),infinite=str(inf),B=str(B),table=out)
if __name__=='__main__':
 out=dict(inventory=len(F),certified_primes=len(proved),excluded_periods=len(excluded),odd=check([(3,1),(6,2),(12,1)],Q(1,32)),even=check([(1,7),(2,11),(4,5)],Q(1,64)))
 assert out['odd']['table'][0][1]==69 and out['even']['table'][0][1]==139
 print(json.dumps(out,indent=2))
