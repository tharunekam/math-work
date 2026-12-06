"""Rebuild exact full/one-free squared-coordinate incidence data in batches.
Usage: python incidence_replay.py START STOP (0..36); then concatenate rows in order.
Input dependencies are from the rank-six archive, including verified certificates.
"""
from collections import Counter
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import sys,json
sys.path.insert(0,'prior')
from rank15 import done as pocklington
from verify_mixed_pair_cert_min import done as mixed,J as certs
V=(7,11,13,17,19,23,29,31)
def prime(p):return p in pocklington or p in mixed or (p>2 and p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2)))
def singleton(q):
 a,b=2,1
 for _ in range(q):a,b=b,a+b
 n=a*(a*a+3);P=[];d=2
 while d*d<=n:
  if n%d==0:
   if d!=2:P.append(d)
   while n%d==0:n//=d
  d+=1 if d==2 else 2
 if n>2:P.append(n)
 return sorted(P)
def pair(S):
 P=set()
 for row in json.load(open('pair20_caps.json')):
  if tuple(row['S'])==S:P.update(p for p in row['valid'] if prime(p))
 for row in json.load(open('complete_pair_certs.json'))['rows']:
  if tuple(row['S'])==S:P.update(q for q,e,ok,b in row['chunks'] if b)
 for row in certs['rows']:
  if tuple(row['S'])==S:P.update(q for q,e in row['chunks'])
 return sorted(P)
def maxima(A,B,T,p):
 a=Counter((x+y)%p for x in A for y in T);b=Counter((x+y)%p for x in B for y in T)
 return [max(a.values()),max(b.values()),max((a+b).values())]
def make(S):
 D=prod(S);P=singleton(D) if len(S)==1 else pair(S);rows=[]
 for p in P:
  assert prime(p);f=[0,1]
  for _ in range(6*D):f.append((f[-1]+f[-2])%p)
  m=1 if f[2*D:2*D+2]==[0,1] else 3
  if f[2*m*D:2*m*D+2]!=[0,1] or any(f[2*m*D//q:2*m*D//q+2]==[0,1] for q in S):continue
  A=f[2:6*D:6];B=f[4:6*D:6];whole=[];part={str(q):[] for q in S}
  for b in range(6):
   T=[(t,f[t]**2%p) for t in range(b,6*D,6)];whole.append(maxima(A,B,[x for _,x in T],p))
   if len(S)==2:
    for q in S:
     fixed=D//q;groups=[[] for _ in range(fixed)]
     for t,x in T:groups[t%fixed].append(x)
     assert all(len(g)==q for g in groups)
     part[str(q)].append(list(map(max,zip(*(maxima(A,B,g,p) for g in groups)))))
  row=[p,m,whole]
  if len(S)==2:row.append(part)
  rows.append(row)
 return dict(S=S,rows=rows)
if __name__=='__main__':
 supports=[(q,) for q in V]+list(combinations(V,2));start,end=map(int,sys.argv[1:3]);out=[]
 for S in supports[start:end]:
  out.append(make(S));print(S,len(out[-1]['rows']),flush=True)
  Path(f'incidence_{start}_{end}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
