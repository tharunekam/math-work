"""Find actual residual-ratio seeds, selecting common prime pairs after the mismatch primes.
No floating point norm tests; deterministic seed, exact integer arithmetic.
"""
from itertools import product
from math import isqrt,gcd
import random,json
from collections import Counter

def mul(z,w):return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def norm(z):return z[0]**2+z[1]**2
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def factor(p):
 for a in range(1,isqrt(p)+1,2):
  b=isqrt(p-a*a)
  if b*b==p-a*a and b%2==0:return a,b
 raise ValueError(p)
def residual(P,s):
 z=w=(1,0)
 for i,(p,q) in enumerate(P):
  a,b=factor(p),factor(q)
  if s>>i&1:a,b=b,a
  z=mul(z,a);w=mul(w,b)
 d=norm((z[0]+w[0],z[1]+w[1]));assert d%4==0
 return d//4

def find(g,trials,seed=32):
 rng=random.Random(seed+g);primes=[p for p in range(5,300,4) if prime(p)]
 best=None;tests=0
 for trial in range(trials):
  raw=rng.sample(primes,2*g); P=list(zip(raw[::2],raw[1::2]));R=[residual(P,s) for s in range(2**g)]
  possible={}
  for s in range(2**g):
   for h in range(g):
    if s>>h&1:continue
    t=s^(1<<h);d=gcd(R[s],R[t]);a,b=R[s]//d,R[t]//d;tests+=1
    if a==b or a in raw or b in raw or a%4!=1 or b%4!=1 or not prime(a) or not prime(b):continue
    # D(s)=R(s)*q_h[0], D(t)=R(t)*q_h[1].
    possible.setdefault((h,b,a),[]).append((s,t))
  if not possible:continue
  # choose compatible row assignments to maximize number of simultaneous certified edges
  options=[]
  for h in range(g):options.append([None]+[k for k in possible if k[0]==h])
  for combo in product(*options):
   used=[p for k in combo if k for p in k[1:]]
   if len(used)!=len(set(used)):continue
   score=sum(len(possible[k]) for k in combo if k)
   if best is None or score>best['score']:
    common=[list(k[1:]) if k else None for k in combo]
    best=dict(g=g,trial=trial,score=score,P=P,common=common,R=R,witnesses=[list(v) for k in combo if k for v in possible[k]])
  if best and best['score']>=3:break
 if best:best['tests']=tests;best['trials_completed']=trial+1
 return best
if __name__=='__main__':
 print(json.dumps([find(g,10000 if g<5 else 3000) for g in range(2,6)],indent=2))
