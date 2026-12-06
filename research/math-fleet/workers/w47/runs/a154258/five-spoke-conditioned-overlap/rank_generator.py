import sys; sys.set_int_max_str_digits(0)
from five import *
from verify_independent import primitive,prime
from math import isqrt
# generate exact prime candidate flags in j range, no probable prime testing
@lru_cache(None)
def primes_upto(n):
 a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
 for p in range(2,isqrt(n)+1):
  if a[p]:a[p*p::p]=b'\0'*((n-p*p)//p+1)
 return tuple(i for i,v in enumerate(a) if v)
def cand(h,J):
 # inclusive j=1..J, exact sieve, correct p itself
 flags=[bytearray(b'\1')*(J+1) for _ in range(2)]
 for p in primes_upto(isqrt(h*J+1)):
  if h%p==0:continue
  u=pow(h,-1,p)
  for f,sign in zip(flags,(-1,1)):
   a=(-sign*u)%p
   f[a::p]=b'\0'*((J-a)//p+1) if a<=J else b''
   j,r=divmod(p-sign,h)
   if r==0 and 1<=j<=J:f[j]=1
 return [(j,h*j+sign) for j in range(1,J+1) for f,sign in zip(flags,(-1,1)) if f[j]]
def calc(S,m,N,old):
 h=2*m*prod(S); K=10000 if len(S)==2 else 1000
 J=10*K
 cs=cand(h,J+5*K)
 R=N; found=[]
 for j,p in cs:
  if j>J:break
  if R%p==0:
   found.append(p)
   while R%p==0:R//=p
 v=1;k=0
 for j,p in cs:
  if j<=J:continue
  v*=p
  if v>R:break
  k+=1
 else:raise ValueError('not enough candidates')
 assert len(found)+k<=old[0]
 return [len(found)+k,found,k,R.bit_length(),J,str(v//p),p]
if __name__=='__main__':
 data={};ranks={}
 for r in rows:
  S=tuple(r['support']);
  if len(S) not in (2,3):continue
  N=primitive(S,1); M=primitive(S,3)//N
  a=[calc(S,m,z,old) for m,z,old in zip((1,3),(N,M),r['ranks'])]
  data[str(S)]=a;ranks[S]=sum(x[0] for x in a)
  print(S,'old',sum(x[0] for x in r['ranks']),'new',ranks[S],flush=True)
 json.dump(data,open('ranks.json','w'),indent=2)
