"""Replay 21 new certified pair-incidence rows and nine selected 21/22 bounds.
Stage the original 20/21 prerequisites with stage_archive_next.sh; copy this
script, the two new JSONs, and archive_next_raw_replay.py into that directory.
The exact local Counter and independent doubling/sort replays passed; this
combined raw-source entrypoint is not yet hosted-tested.
"""
from archive_next_raw_replay import h, verify
from collections import Counter
from itertools import groupby
from pathlib import Path
from math import prod
from fractions import Fraction
import hashlib,json

def read(fn,sha):
 data=Path(fn).read_bytes()
 assert hashlib.sha256(data).hexdigest()==sha,fn
 return json.loads(data)

def fib(n,p):
 if n==0:return 0,1
 a,b=fib(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
 return (d,(c+d)%p) if n%2 else (c,d)

def counts(A,B,T,p):
 a=Counter((x+y)%p for x in A for y in T)
 b=Counter((x+y)%p for x in B for y in T)
 return [max(a.values()),max(b.values()),max((a+b).values())]

def mult(X,Y,p):
 v=sorted((x+y)%p for x in X for y in Y)
 return max(len(list(g)) for _,g in groupby(v))

def maxima(A,B,T,p):
 return [mult(A,T,p),mult(B,T,p),mult(A+B,T,p)]

def reconstruct(S,m,p,independent):
 D=prod(S)
 if independent:
  f=[fib(n,p)[0] for n in range(6*D)]
  assert fib(2*m*D,p)==(0,1)
  assert all(fib(2*m*D//q,p)!=(0,1) for q in S)
  assert m==1 or fib(2*D,p)!=(0,1)
  count=maxima
 else:
  f=[0,1]
  for _ in range(6*D):f.append((f[-1]+f[-2])%p)
  assert f[2*m*D:2*m*D+2]==[0,1]
  assert all(f[2*m*D//q:2*m*D//q+2]!=[0,1] for q in S)
  assert m==1 or f[2*D:2*D+2]!=[0,1]
  count=counts
 A=f[2:6*D:6];B=f[4:6*D:6]
 whole=[];part={str(q):[] for q in S}
 for b in range(6):
  T=[(i,f[i]**2%p) for i in range(b,6*D,6)]
  whole.append(count(A,B,[x for _,x in T],p))
  for q in S:
   fixed=D//q;groups=[[] for _ in range(fixed)]
   for i,x in T:groups[i%fixed].append(x)
   assert all(len(g)==q for g in groups)
   part[str(q)].append(list(map(max,zip(*(count(A,B,g,p) for g in groups)))))
 return whole,part

if __name__=='__main__':
 raw=read('archive-incidence-21.json','7c2709c85cf3d8d0c5cb99161248bd1965cf10bf1708dc4e5f0cc5ffe9c6584e')
 # archive_next_raw_replay imported and checked exact_pair_verify; use only
 # factors in its verified compact quotient list, never duplicate old rows.
 eligible={(tuple(S),m,int(p)) for S,m,old,new,fs in json.load(open('compact.json'))['rows'] for p,e in fs}
 n=visits=0
 for rec in raw:
  S=tuple(rec['S']);seen={row[0] for row in h.J.get(S,[])}
  for p,m,whole,part in rec['rows']:
   assert (S,m,p) in eligible and p not in seen
   assert reconstruct(S,m,p,False)==(whole,part)
   assert reconstruct(S,m,p,True)==(whole,part)
   seen.add(p);n+=1;visits+=36*prod(S)**2
  h.J.setdefault(S,[]).extend(rec['rows'])
 assert n==21 and visits==119752884
 rows=read('refine-archive-incidence-final-21-22.json','0f3564e84b57d73f1433fb96b03b61b7b30ea67ea89dcb5e61e191798c0271cb')
 loss=0
 for x in rows:
  r=h.solve(x['parity'],tuple(x['U']),tuple(x['free']),x['k'])
  assert json.loads(json.dumps(r))==x
  loss+=verify(x)
 assert loss==24 and len(rows)==9
 assert [sum(r['parity']==p and Fraction(r['minimum'])>0 for r in rows) for p in (0,1)]==[1,5]
 print('PASS: 21 new incidence rows, 119752884 visits per method; 24 allocation rows, 786432 endpoints per method.')
