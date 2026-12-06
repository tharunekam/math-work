"""Independent quotient and tail-cap replay for the pair20 screen."""
from rank15 import V,R,combinations,prod
import json
from pathlib import Path
from hashlib import sha256

def fib(n):
 if n==0:return 0,1
 a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
 return (d,c+d) if n%2 else (c,d)
def luc(n):
 a,b=fib(n);return 2*b-a

def quotient(s,m):
 a,b=s
 z,r=divmod(luc(m*a*b)*luc(m),luc(m*a)*luc(m*b))
 assert r==0
 if m==3:
  z,r=divmod(z,quotient(s,1));assert r==0
 return z
raw=Path('pairs20_fib.txt').read_bytes()
assert raw==Path('pairs20_luc.txt').read_bytes()
assert sha256(raw).hexdigest()=='32b836374c6661dafcdcb2e6e70f91b734fa045435f43d38e01076d6489aec8e'
rows=json.loads(Path('pair20_caps.json').read_text());seen=set();improved=tests=0
assert len(rows)==56
for line,row in zip(raw.decode().splitlines(),rows,strict=True):
 mask,m,J,t,_,_,_,nh,*hits=map(int,line.split())
 s=tuple(q for i,q in enumerate(V) if mask>>i&1);h=2*m*prod(s)
 assert len(s)==2 and m in (1,3) and J==20000000 and (s,m) not in seen
 assert tuple(row['S'])==s and row['m']==m and row['tests']==t
 assert len(hits)==nh and hits==sorted(set(hits)) and all(h<p<=h*J+1 and p%h==1 and p%5 in (1,4) for p in hits)
 z=quotient(s,m);valid=[p for p in hits if z%p==0];tail=h*(J+1)+1
 assert row['valid']==valid and row['tail']==tail and row['bits']==z.bit_length()
 lo,hi=0,z.bit_length()+1;z0=z//prod(valid)
 while hi-lo>1:
  mid=(lo+hi)//2
  if tail**mid<=z0:lo=mid
  else:hi=mid
 assert tail**lo*prod(valid)<=z<tail**(lo+1)*prod(valid)
 old=R[frozenset(s)][m==3];new=min(old,len(valid)+lo)
 assert row['old']==old and row['new']==new
 improved+=new<old;tests+=t;seen.add((s,m))
assert seen=={(s,m) for s in combinations(V,2) for m in (1,3)}
assert improved==31 and tests==130473932
print('PASS independent Fibonacci quotient and binary tail-power replay:',len(seen),'rows;',improved,'strictly improved; screens',tests,'candidates each')
