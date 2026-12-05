"""Extend the accepted BudgetWalk engine's verified divisor and jump tables for the 47 case."""
from pathlib import Path
import sys,json,math,functools,itertools,hashlib,tarfile,time
from sympy import isprime,factorint,primerange
here=Path(__file__).resolve().parent
d=json.loads((here/'budget-47-after43.json').read_text())
rows=sorted((int(w),k) for w,k in d['requests'].items())
@functools.lru_cache(maxsize=None)
def prime(p):return bool(isprime(p))
small=list(primerange(2,98)); primorial=2305567963945518424753102147331756070
extra={}; primes=set(); checked=0
@functools.lru_cache(maxsize=None)
def default(p):
 for f in small:
  if f<p and p%f==0:return f
 if p in (1,2,3,5) or all(pow(a,p-1,p)==1 for a in (2,3,5)):return 0
 a=b=2
 for k in range(512):
  a=(a*a+1)%p;b=(b*b+1)%p;b=(b*b+1)%p
  f=math.gcd(abs(a-b),p)
  if f>1:return f if f<p and f<1<<40 else None
 return None
def proper(p):
 fs=factorint(p)
 return min(k for k in fs if 1<k<p)
def vbytes(n):
 out=[]
 while n>=128:out.append((n%128)+128);n//=128
 return bytes(out+[n])
pages=[]
for k0 in range(0,len(rows),128):
 chunk=rows[k0:k0+128];last=0;packet=b''
 for w,k in chunk:
  # Lean's gather may request w=1,k=0 when H<2; those rows are unreachable here.
  assert k>=1,(w,k)
  delta=w if last==0 else (w-last)//2;assert last==0 or last+2*delta==w
  last=w;packet+=vbytes(8*delta+min(7,k-1))
  if k>=8:packet+=vbytes(k-8)
  for i in range(1,k+1):
   q=(w<<i)-1;h=default(q)
   if q==1 or prime(q):
    primes.add(q);assert h in (0,None)
    if h is None:packet+=vbytes(0)
   else:
    if h==0:extra[q]=proper(q);h=extra[q]
    if h is None:
     f=proper(q);assert 1<f<1<<40 and q%f==0;packet+=vbytes(f)
    else:assert 1<h<1<<40 and q%h==0
   checked+=1
 pages.append((chunk[0][0],len(chunk),packet.hex()))
for p in sorted(primes):
 for j in range(1,31):
  q=2*j*p-1
  if q<2 or prime(q):break
  g=math.gcd(q,primorial)
  if 1<g<q and g<1<<48:continue
  f=default(q)
  if f is None or f==0:
   f=proper(q);assert 1<f<1<<40 and q%f==0;extra[q]=f
out={'row_cells':checked,'unique_hits':len(primes),'pages':pages,'exceptions':sorted(extra.items())}
(here/'budget47-table.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print('pages',len(pages),'bytes',sum(len(s)//2 for _,_,s in pages),'exceptions',len(extra),'hits',len(primes),'cells',checked,flush=True)
