# Exploratory only: floating-point pruning is NOT a proof certificate.
import math, time, json
from functools import lru_cache
from itertools import product
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sympy as sp
TARGET=Fraction(134893431,2**27)
MAX_NODES=100000
MAX_DEPTH=24
START=time.monotonic()
STATS=Counter()
LEAVES=[]

def canonical(fs):
 return tuple(sorted((int(p),int(e)) for p,e in fs.items() if e))

def divisors(fs):
 keys=tuple(p for p,e in fs); exps=tuple(e for p,e in fs)
 out=[]
 for es in product(*(range(e+1) for e in exps)):
  out.append((math.prod(p**e for p,e in zip(keys,es)),es))
 return keys,exps,out

@lru_cache(maxsize=200000)
def first_prime(d,N):
 a=max(1,(N//d).bit_length())
 while d*2**a-1<N:a+=1
 for _ in range(100):
  r=d*2**a-1
  if sp.isprime(r):return r
  a+=1
 return d*2**a-1 # still safe upper-cap floor, even if composite

@lru_cache(maxsize=50000)
def mersenne_log(N):
 # Sum exact candidate-prime-exponent charges through255; include all odd
 # exponent charges above255 as a negligible overestimate (not represented).
 out=0.0
 for a in sp.primerange(2,256):
  r=2**int(a)-1
  if r>=N and sp.isprime(r):out+=math.log1p(2/(r-1))
 return out

def cap(fs,N):
 keys,exps,ds=divisors(fs)
 options=[]
 for d,es in ds:
  if d==1:continue
  r=first_prime(d,N)
  options.append((es,math.log1p(2/(r-1)),r,d))
 @lru_cache(None)
 def best(state):
  ans=(0.0,())
  for es,w,r,d in options:
   if all(e<=b for e,b in zip(es,state)):
    z=best(tuple(b-e for e,b in zip(es,state)))
    if z[0]+w>ans[0]:ans=z[0]+w,z[1]+((r,d),)
  return ans
 z=best(exps)
 return z[0]+mersenne_log(N),z[1]

def dfs(fs,A,path,N):
 STATS['nodes']+=1
 if STATS['nodes']>MAX_NODES or time.monotonic()-START>240:
  LEAVES.append({'path':path,'A':A,'reason':'resource'});return
 delta=float(TARGET/A-1)
 if delta<=0:STATS['over']+=1;return
 logcap,roots=cap(fs,N)
 if logcap<math.log1p(delta)*(1-1e-12):
  STATS['cap_pruned']+=1;return
 if len(path)>=MAX_DEPTH:
  LEAVES.append({'path':path,'A':A,'delta':delta,'roots':roots,'reason':'depth'});return
 M=sum(e for _,e in fs)
 U=int((4*M+16)/delta)+2 # deliberately loose finite candidate upper bound
 U=min(U,2**199)
 keys,exps,ds=divisors(fs)
 candidates=[]
 for d,es in ds:
  a=max(1,(N//d).bit_length())
  while d*2**a-1<N:a+=1
  while (r:=d*2**a-1)<=U:
   if sp.isprime(r) and A*Fraction(r+1,r)<TARGET:
    candidates.append((r,d,es))
   a+=1
 candidates.sort()
 STATS['candidates']+=len(candidates)
 for r,d,es in candidates:
  fs2={q:e-x for (q,e),x in zip(fs,es)}
  fs2[r]=fs2.get(r,0)+1
  dfs(canonical(fs2),A*Fraction(r+1,r),path+[r],r+1)
  if STATS['nodes']>MAX_NODES or time.monotonic()-START>240:break

if __name__=='__main__':
 dfs(canonical({3:4,31:1,47:1,127:1}),Fraction(1),[],414)
 report={'seconds':time.monotonic()-START,'stats':dict(STATS),'leaves':LEAVES}
 Path(__file__).with_suffix('.result.json').write_text(json.dumps(report,default=str))
 print(json.dumps({'seconds':report['seconds'],'stats':report['stats'],'leaf_count':len(LEAVES),'first_paths':[x['path'] for x in LEAVES[:12]]},default=str))
