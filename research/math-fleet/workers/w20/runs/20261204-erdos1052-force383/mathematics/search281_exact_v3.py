# Exact rational exploratory certificate search. General reduction lemmas are not yet formalized.
from no383_explore import canonical, divisors, first_prime
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from pathlib import Path
import sympy as sp
import math, json, time
UPPER=F(268830171,2**28)
LOWER=UPPER*F(2**200,2**200+1)
SEED=F(2**200+1,2**200-1)
START=time.monotonic(); STATS=Counter(); OPEN=[]; RECORDS=[]
MIN_MARGIN=F(1); MAX_U=0; MAX_R=0
USE_SHARP=True
PREV=json.loads(Path(__file__).with_name('search281_exact_v2.result.json').read_text())
RECORDS=PREV['records']; BY_PATH={tuple(r['path']):r for r in RECORDS}
STATS.update(PREV['stats']); MIN_MARGIN=F(PREV['min_margin']); MAX_U=PREV['max_U']; MAX_R=PREV['max_r']
@lru_cache(None)
def closed(path):
 rec=BY_PATH.get(path)
 if rec is None:return False
 if rec['kind'] in ('pruned','no_candidates'):return True
 if rec['kind']=='branch':return all(closed(path+(r,)) for r in rec['candidates'])
 return False
CLOSED={path for path in BY_PATH if closed(path)}

@lru_cache(maxsize=200000)
def charge(r):
 if not USE_SHARP:return F(r+1,r-1)
 # First allowed prime successor, or a conservative lower bound after40 tests.
 k=2
 for _ in range(40):
  g=k*r-1
  if sp.isprime(g):break
  k+=2
 else:g=k*r-1
 return F(r+1,r)*F(g+1,g-1)

@lru_cache(maxsize=100000)
def mersenne_cap(N):
 # Exact finite prime candidates below exponent61; all odd exponents thereafter.
 z=F(1)
 for a in [2,3,5,7,13,17,19,31]:
  r=2**a-1
  if r>=N:z*=charge(r)
 k=max(61,(N+1).bit_length()-1)
 while 2**k-1<N:k+=1
 if k%2==0:k+=1
 t=3*2**(k-3)
 return z*F(t,t-1)

def cap(fs,N):
 keys,exps,ds=divisors(fs)
 options=[]
 for d,es in ds:
  if d==1:continue
  r=first_prime(d,N)
  options.append((es,charge(r),r,d))
 @lru_cache(None)
 def best(state):
  ans=F(1)
  for es,w,r,d in options:
   if all(e<=b for e,b in zip(es,state)):
    z=best(tuple(b-e for e,b in zip(es,state)))*w
    if z>ans:ans=z
  return ans
 return best(exps)*mersenne_cap(N)

def dfs(fs,A,path,N):
 global MIN_MARGIN,MAX_U,MAX_R
 if tuple(path) in CLOSED:
  STATS['cached_subtrees']+=1;return
 STATS['nodes']+=1; STATS['max_depth']=max(STATS['max_depth'],len(path))
 rec=BY_PATH.get(tuple(path))
 if rec is None:
  rec={}; RECORDS.append(rec); BY_PATH[tuple(path)]=rec
 rec.clear();rec.update(path=path,budget=fs,A=str(A),N=N,kind='entered')
 if STATS['nodes']>100000 or time.monotonic()-START>150:
  OPEN.append({'path':path,'reason':'resource'});return
 need=LOWER/(A*SEED)
 if need<=1:
  OPEN.append({'path':path,'reason':'seed_scale'});return
 bound=cap(fs,N)
 if bound<need:
  STATS['cap_pruned']+=1
  MIN_MARGIN=min(MIN_MARGIN,need-bound)
  rec.update(kind='pruned',cap=str(bound),need=str(need))
  return
 if len(path)>=40:
  OPEN.append({'path':path,'reason':'depth'});return
 M=sum(e for _,e in fs)
 ub=F(2*M+4)/(need-1)+2*M+3
 U=ub.numerator//ub.denominator+1
 MAX_U=max(MAX_U,U)
 if U>=2**199:
  OPEN.append({'path':path,'reason':'huge_cutoff','U':U});return
 keys,exps,ds=divisors(fs); candidates=[]
 for d,es in ds:
  a=max(1,(N//d).bit_length())
  while d*2**a-1<N:a+=1
  while (r:=d*2**a-1)<=U:
   if sp.isprime(r) and A*F(r+1,r)<UPPER:candidates.append((r,d,es))
   a+=1
 candidates.sort(); STATS['candidates']+=len(candidates)
 rec.update(kind='branch',U=U,candidates=[r for r,d,es in candidates])
 if not candidates:
  STATS['no_candidates']+=1
  rec['kind']='no_candidates'
 for r,d,es in candidates:
  MAX_R=max(MAX_R,r)
  fs2={q:e-x for (q,e),x in zip(fs,es)}; fs2[r]=fs2.get(r,0)+1
  dfs(canonical(fs2),A*F(r+1,r),path+[r],r+1)
  if STATS['nodes']>100000 or time.monotonic()-START>150:
   OPEN.append({'path':path,'reason':'unvisited_siblings'});break

if __name__=='__main__':
 dfs(canonical({3:3,31:1,127:1,281:1}),F(1),[],681)
 report={'seconds':time.monotonic()-START,'stats':dict(STATS),'unique_nodes':len(RECORDS),'open':OPEN,'max_U':MAX_U,'max_r':MAX_R,'min_margin':str(MIN_MARGIN),'min_margin_float':float(MIN_MARGIN),'records':RECORDS}
 Path(__file__).with_suffix('.result.json').write_text(json.dumps(report))
 print(json.dumps({k:v for k,v in report.items() if k!='records'}))
