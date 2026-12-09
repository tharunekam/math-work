from math import gcd,isqrt,prod
from fractions import Fraction as Q
from collections import Counter,defaultdict
from functools import lru_cache
from sympy import factorint
import json,numpy as np
N=100000;R=10**9
@lru_cache(None)
def fib(n,p=0):
 if n==0:return (0,1)
 a,b=fib(n//2,p);c=a*(2*b-a);d=a*a+b*b
 if p:c%=p;d%=p
 x,y=(d,c+d) if n&1 else (c,d)
 return (x%p,y%p) if p else (x,y)
prime_proved={2}
def prime(p):
 if p in prime_proved:return
 fac=factorint(p-1);assert prod(int(q)**int(e) for q,e in fac.items())==p-1
 for q in fac:assert 1<int(q)<p;prime(int(q))
 # Lucas primality: full factorization of p-1 and one full-order unit.
 a=2
 while not(pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac)):a+=1;assert a<p
 prime_proved.add(p)
periods=list(range(1,181))+[192,216,240,288,360,270,200,320,432,252,210,198,336,720,264,480,300,234,324,504,540,576]+json.load(open('extra-periods.json'))
faclog=json.load(open('factors.json'));assert set(map(int,faclog))==set(periods)
period={};excluded=set()
for P in periods:
 a,b=fib(P);fac={int(q):e for q,e in faclog[str(P)].items()};assert prod(q**e for q,e in fac.items())==gcd(a,b-1)
 for p in fac:
  prime(p)
  if p==2:continue
  q=P
  for ell in factorint(q):
   while q%ell==0 and fib(q//ell,p)==(0,1):q//=ell
  assert q%2==0 and fib(q,p)==(0,1) and all(fib(q//ell,p)!=(0,1) for ell in factorint(q))
  assert period.get(p,q)==q;period[p]=q
 if P>180:excluded.update(i for i in range(182,P+1,2) if P%i==0)
# Totients by smallest prime factor recurrence, different from primary sieve.
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
 if spf[p]==p:
  for v in range(p*p,N+1,p):
   if spf[v]==v:spf[v]=p
phi=[0,1]+[0]*(N-1)
for n in range(2,N+1):
 p=spf[n];q=n//p;phi[n]=phi[q]*(p if q%p==0 else p-1)
phi=np.array(phi,dtype=np.int64);period_array=np.array([p for p in range(182,N+1,2) if p not in excluded],dtype=np.int64)
cert=json.load(open('certificate.json'));ms=sorted({m for case in cert for _,_,ws in case['leaves'] for m,a,w in ws});sup={}
for m in ms:
 n=fib(m)[0];fac=factorint(n);assert prod(int(p)**e for p,e in fac.items())==n
 for p in fac:prime(int(p))
 sup[m]=set(map(int,fac))-{2}
@lru_cache(None)
def hist(p,m,d,a):
 l=period[p];g=gcd(l,d);q=l//gcd(l,m);gg=gcd(q,d);c=Counter(fib(m*u,p)[0] for u in range(q) if gcd(u,q)==1 and u%gg==a%gg);den=int(phi[q]//phi[gg]);assert sum(c.values())==den and c[0]==(den if p in sup[m] else 0);return c,den
out=[]
for case in cert:
 H=case['anchors'];k=case['k'];parity=case['parity'];ls=case['leaves'];assert sorted(x[0] for x in ls)==list(range(1<<len(H))) and set(H)<=period.keys() and len(set(H))==len(H)
 bs=[]
 for mask,d,ws in ls:
  D={p for j,p in enumerate(H) if mask>>j&1};W=sum(w for m,a,w in ws);assert W>0 and W*R*max(1,d)<2**62 and len({(m,a) for m,a,w in ws})==len(ws)
  assert all(m>0 and w>0 and int(m%3==0)==parity and 0<=a<d and gcd(a,d)==1 for m,a,w in ws)
  C=Q(sum(w*len(sup[m]-D) for m,a,w in ws),W)
  # Instead of accumulating rounded per-multiplier bounds, round the aggregated unit mass for each m,g first.
  totals=np.zeros(len(period_array),dtype=np.int64);end=0
  for m in {m for m,a,w in ws}:
   aw=[(a,w) for m0,a,w in ws if m0==m];q=period_array//np.gcd(period_array,m);gg=np.gcd(q,d);c=np.where((m%2==0)&(q%4!=0),1,2)
   for g in range(1,d+1):
    if d%g:continue
    mass=max(sum(w for a,w in aw if a%g==r) for r in range(g) if gcd(r,g)==1)
    # mass/W rounded upward at scale R; phi(g) then collision/phi(q).
    weight=(mass*R+W-1)//W
    totals+=np.where(gg==g,(weight*int(phi[g])*c+phi[q]-1)//phi[q],0)
   mass=max(w for a,w in aw);den=max(1,isqrt(N//(2*m)));end+=(2*int(phi[d])*((mass*R+W-1)//W)+den-1)//den
  B=Q(max(int(totals.max()),end),R)
  vals={}
  for p in period:
   hs=[(w,*hist(p,m,d,a)) for m,a,w in ws];rs=set().union(*(set(h) for w,h,u in hs))-{0}
   v=max((sum(Q(w*h[r],W*u) for w,h,u in hs) for r in rs),default=Q(0))
   vals[p]=v if p in D else v-Q(sum(w for m,a,w in ws if p in sup[m]),W)
  upper=C+sum(vals[p] for p in D)+sum(sorted([v for p,v in vals.items() if p not in H]+[B]*k+[Q(0)]*k,reverse=True)[:k-len(D)])
  assert upper<3,(parity,mask,upper);bs.append([mask,d,str(B),str(upper)])
 worst=max(bs,key=lambda r:Q(r[3]));out.append(dict(parity=parity,k=k,leaves=len(bs),worst=worst,worst_decimal=float(Q(worst[3])),bounds=bs))
print(json.dumps(dict(inventory=len(period),lucas_primes=len(prime_proved),multipliers=ms,tail_profiles=len(period_array)+1,results=out),indent=2))
