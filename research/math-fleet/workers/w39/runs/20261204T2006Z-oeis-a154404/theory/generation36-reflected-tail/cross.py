from math import gcd,prod
from collections import Counter,defaultdict
from fractions import Fraction as Q
from sympy import factorint
import json
N=100000

def fib(n,p=None):
 a,b=0,1
 for bit in bin(n)[2:]:
  c=a*(2*b-a);d=a*a+b*b
  a,b=(d,c+d) if bit=='1' else (c,d)
  if p:a%=p;b%=p
 return a,b

prime={2}
def prove(p):
 if p in prime:return
 fac=factorint(p-1);assert prod(int(q)**int(e) for q,e in fac.items())==p-1
 for q in fac:assert 1<q<p;prove(int(q))
 for a in range(2,p):
  if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac):break
 else:raise AssertionError(p)
 prime.add(p)
periods={};excluded=set()
for S,fac in json.load(open('factors.json')).items():
 P=int(S);a,b=fib(P)
 assert prod(int(q)**e for q,e in fac.items())==gcd(a,b-1)
 for q in fac:
  p=int(q);prove(p)
  if p==2 or p in periods:continue
  l=P
  for r in factorint(P):
   while l%r==0 and fib(l//r,p)==(0,1):l//=r
  assert fib(l,p)==(0,1) and l%2==0
  periods[p]=l
 excluded.update(d for d in range(182,P+1,2) if P%d==0)
# Independent totient recurrence via smallest prime factors.
spf=list(range(N+1))
for p in range(2,int(N**.5)+1):
 if spf[p]==p:
  for i in range(p*p,N+1,p):
   if spf[i]==i:spf[i]=p
phi=[0,1]
for n in range(2,N+1):
 p=spf[n];t=n//p;phi.append(phi[t]*(p if t%p==0 else p-1))
def v2(n):return (n&-n).bit_length()-1

def cost(P,ws):
 W=sum(w for m,w in ws);z=defaultdict(Q)
 for m,w in ws:
  g=gcd(m,P)
  if g==P or (P%4==0 and g==P//2):continue
  z[g]+=Q(w,W*phi[P//g])
 O=E=Q(0)
 for g,a in z.items():
  if g%2:O=max(O,a*min(2,phi[P//g]));continue
  if P%4:E=max(E,a);continue
  j=v2(g);b=v2(P)
  h=2*g if j==b-1 else g//2 if j==b else g
  E=max(E,a*min(2,phi[P//g]) if h==g else a+z.get(h,0))
 return O+E

def run(ws,B):
 W=sum(w for m,w in ws);C=Q(0);short=[];long=[]
 for m,w in ws:
  fac=factorint(fib(m)[0]);assert all(p==2 or p in periods for p in fac)
  C+=Q(w*sum(p!=2 for p in fac),W)
 for p,l in periods.items():
  d=defaultdict(Q);Z=Q(0)
  for m,w in ws:
   q=l//gcd(m,l)
   if fib(m,p)[0]==0:Z+=Q(w,W)
   for u in range(q):
    if gcd(u,q)==1:d[fib(m*u,p)[0]]+=Q(w,W*phi[q])
  assert sum(d.values())==1 and d[0]==Z
  V=max((a for r,a in d.items() if r),default=Q(0))
  if p!=5:assert V<=cost(l,ws)
  (short if l<=180 else long).append(V-Z)
 tail=max(cost(P,ws) for P in range(182,N+1,2) if P not in excluded)
 def root(n):
  lo,hi=0,n+1
  while hi-lo>1:
   m=(hi+lo)//2
   if m**3<=n:lo=m
   else:hi=m
  return lo
 inf=sum(Q(2*w,W*root(2*(N//m)**2//9)) for m,w in ws)
 assert max(tail,inf)<=B
 short=sorted(short+[Q(0)]*100,reverse=True);long=sorted([max(B,v) for v in long]+[B]*200,reverse=True)
 out=[]
 for s in range(100):
  A=C+sum(short[:s]);k=0
  if A>=3:break
  while A+sum(long[:k+1])<3:k+=1
  out.append([s,k,str(A+sum(long[:k]))])
 return dict(weights=ws,charge=str(C),tail=str(tail),infinite=str(inf),B=str(B),table=out)
out=dict(inventory=len(periods),certified_primes=len(prime),excluded_periods=len(excluded),odd=run([(3,1),(6,2),(12,1)],Q(1,32)),even=run([(1,7),(2,11),(4,5)],Q(1,64)))
assert json.loads(json.dumps(out))==json.load(open('result.json'))
print('Exact independent replay agrees:',len(periods),'odd primes;',len(prime),'certified primes; all cutoff rows.')
