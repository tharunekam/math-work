"""Generation 37 exact capacity certificate. Run in this directory, beside generation36-reflected-tail."""
import os,sys,json,hashlib
from pathlib import Path
from functools import lru_cache
from math import isqrt,prod
HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'generation36-reflected-tail'
if not OLD.exists(): OLD=HERE # local audit layout
sys.path.insert(0,str(OLD));os.chdir(OLD)
from tail_exact import *
os.chdir(HERE)
assert len(F)==256 and len(excluded)==72
assert hashlib.sha256((OLD/'factors.json').read_bytes()).hexdigest()=='0bde65cac2495ef726e78c005f12005c7cff0cd49a25718e593eed1cf3f386cc'
@lru_cache(None)
def fib(n):
 if not n:return 0,1
 a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
 return (d,c+d) if n%2 else (c,d)
@lru_cache(None)
def G(n):
 a,b=fib(n);return gcd(a,b-1)
@lru_cache(None)
def primitive(n):
 r=G(n)
 for q in factorint(n):
  d=G(n//int(q))
  while (g:=gcd(r,d))>1:r//=g
 return r
extra={int(n):{int(q):e for q,e in a.items()} for n,a in json.load(open('new-factors.json')).items()}
for n,fs in extra.items():
 assert n in P and prod(q**e for q,e in fs.items())==primitive(n)
 for q in fs:certify(q)
T=10**6
@lru_cache(None)
def cap(n):
 if n in extra:return 0,list(extra[n])
 r=primitive(n);small=[];c=0;v=1;j=0
 while r>1:
  j+=1
  a=j*n+1 if n%4 else (j*n//2-1 if j%2 else (j//2)*n+1)
  if a>T:
   v*=a
   if v>r:break
   c+=1
  elif r%a==0:
   assert a>=2 and all(a%d for d in range(2,isqrt(a)+1))
   small.append(a)
   while r%a==0:r//=a
 return c,small

def exact_excess(n,p,ws,v=None):
 W=sum(w for m,w in ws);a=defaultdict(int)
 if v is None:
  x,y=0,1;v=[]
  for j in range(n):
   assert j==0 or (x,y)!=(0,1)
   v.append(x);x,y=y,(x+y)%p
  assert (x,y)==(0,1)
 for m,w in ws:
  for j in range(n):
   if gcd(j,n)==1:a[v[m*j%n]]+=w
 assert sum(a.values())==W*phi[n]
 V=Q(max((x for r,x in a.items() if r),default=0),W*phi[n]);Z=Q(a.get(0,0),W*phi[n])
 assert Z==Q(sum(w for m,w in ws if f[m]%p==0),W)
 if p!=5:assert V<=bound(n,ws)
 return max(Q(0),V-Z)

def run(ws):
 W=sum(w for m,w in ws);C=Q(0);short=[];long=[];seen=set(F)
 for m,w in ws:
  fac=factorint(f[m]);assert prod(int(p)**int(e) for p,e in fac.items())==f[m]
  assert all(p==2 or p in F for p in fac)
  C+=Q(w*sum(p!=2 for p in fac),W)
 for p,v in F.items():
  (short if len(v)<=180 else long).append(exact_excess(len(v),p,ws,v))
 B=infinite(ws);hits=[];scanned=0
 for n in P:
  b=bound(n,ws)
  if b<=B:continue
  scanned+=1;k,small=cap(n)
  for p in small:
   assert p not in seen;seen.add(p);long.append(exact_excess(n,p,ws))
  if k:hits.append((n,k,b));long.extend([b]*k)
 long=sorted(long+[B]*1000,reverse=True);short=sorted(short+[Q(0)]*100,reverse=True)
 rows=[]
 for s in range(100):
  z=C+sum(short[:s]);k=0
  if z>=3:break
  while z+long[k]<3:z+=long[k];k+=1
  rows.append([s,k,str(z)])
 return dict(weights=ws,charge=str(C),infinite=str(B),scanned=scanned,profiles=len(hits),capacity=sum(k for _,k,_ in hits),exact_primes=len(seen),table=rows)
if __name__=='__main__':
 out={'inventory':len(F),'excluded':len(excluded),'factored_periods':len(extra),'new_certified_primes':sum(map(len,extra.values())),'odd':run([(3,9),(6,8),(9,3),(12,4)]),'even':run([(1,14),(2,13),(4,10)])}
 assert out['odd']['table'][0][1]>=90 and out['even']['table'][0][1]>=145
 print(json.dumps(out,indent=2))
