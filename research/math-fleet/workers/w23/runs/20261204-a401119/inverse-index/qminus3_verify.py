#!/usr/bin/env python3
"""Verify every low odd half-degree and selected even controls, x^(q-3). No search."""
import math,json,hashlib,sys
from pathlib import Path
P=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('qminus3-effective-witnesses.tsv')
def mod(a,p):
 while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
 return a
def gcdp(a,b):
 while b:a,b=b,mod(a,b)
 return a
def powr(x,e,mul):
 z=1
 for d in bin(e)[2:]:
  z=mul(z,z)
  if d=='1': z=mul(z,x)
 return z
def checkfield(m,p):
 def mul(a,b):
  z=0
  while b:
   k=b&-b;z^=a<<(k.bit_length()-1);b-=k
  return mod(z,p)
 assert p>>m==1 and powr(2,2**m,mul)==2
 for r in range(2,m+1):
  if m%r==0 and all(r%i for i in range(2,math.isqrt(r)+1)):
   assert gcdp(powr(2,2**(m//r),mul)^2,p)==1
 return mul
def pack(a,b,m):return a^(b<<m)
def tower(m,f,eta):
 q=1<<m;tr=0;z=eta
 for _ in range(m):tr^=z;z=f(z,z)
 assert tr==1
 def mul(x,y):
  a,b=x%(1<<m),x>>m;c,d=y%(1<<m),y>>m
  bd=f(b,d)
  return pack(f(a,c)^f(eta,bd),f(a,d)^f(b,c)^bd,m)
 return mul
def row(m,xs,b,mul):
 q=1<<m
 assert len(xs)>=6 and len(set(xs))==len(xs) and all((v^1) in xs for v in xs)
 assert 0<=b<q*q and all(0<=v<q*q for v in xs)
 assert all(powr(v,q-3,mul)^powr(v^1,q-3,mul)==b for v in xs)
 return dict(m=m,exponent=q-3,output=hex(b),distinct_inputs=len(xs))
rows=[]
for line in P.read_text().splitlines():
 ms,ts,es,k,bs,*vs=line.split();m,t,eta=int(ms),int(ts),int(es,16);q=2**m
 cv=lambda v:pack(*(int(w,16) for w in v.split(',')),m)
 rows.append(row(m,list(map(cv,vs)),cv(bs),tower(m,checkfield(m,q^t),eta)))
qs=[r['m'] for r in rows];need=[m for m in range(7,100,2) if not any(m%j==0 for j in range(7,m,2))]
assert qs==need and len(need)==25
cover={m:next(r for r in qs if m%r==0) for m in range(7,100,2)}
# Small even and pre-existing larger controls. The general even proof only needs m=6.
E=[]
for m,poly,x,b in [(2,19,[0,2,4],1),(4,0x11b,[18,22,66],12),(8,65581,[1270,1886,3438],11099)]:
 E.append(row(m,[z^h for z in x for h in (0,1)],b,checkfield(2*m,poly)))
f=checkfield(16,65581);t=tower(16,f,2048);xs=[z^h for z in [49416,93292,106732] for h in (0,1)]
E.append(row(16,xs,f(27406,27406),t))
print(json.dumps(dict(witness_table_sha256=hashlib.sha256(P.read_bytes()).hexdigest(),odd_minimal_rows=rows,odd_below_100_via_odd_index=cover,even_replay_controls=E,small_even_coverage="m=6 restricts to m=2 with odd index 3; the derivative of x^1 is 1 everywhere on GF16."),indent=2))
