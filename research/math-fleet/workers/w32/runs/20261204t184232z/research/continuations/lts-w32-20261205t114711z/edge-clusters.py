from math import gcd,isqrt
from functools import reduce
from itertools import product
import json
SCOPES=[(5,101,109,13),(5,41,101,13),(5,257,269,17),(13,1009,1013,17),(41,257,269,53),(5,13,17,29)]
SIZES=[8,16,32,64,128]
def factor(p):
 for x in range(1,isqrt(p)+1):
  y=isqrt(p-x*x)
  if x*x+y*y==p:return x,y
 raise ValueError(p)
def mul(z,w):return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def norm(z):return z[0]**2+z[1]**2
def delta(a,b):return a[0]-b[0],a[1]-b[1]
def div(z,w):return mul(z,(w[0],-w[1]))
def divides(z,w):return all(x%norm(w)==0 for x in div(z,w))
def cluster(g,m,parity,used,reverse):
 R=isqrt(4*m)+3
 candidates=[mul(g,(x,y)) for x in range(-R,R+1) for y in range(-R,R+1) if (x+y)%2==parity]
 candidates.sort(key=lambda z:(norm(z),(-1 if reverse else 1)*z[0],z[1]))
 out=[z for z in candidates if z not in used][:m]
 assert len(out)==m and norm(out[-1])<norm(g)*(R+1)**2
 return out
def run(primes,n,signs,rev):
 f=[(x,y*s) for (x,y),s in zip(map(factor,primes),signs)]
 g=[mul(f[0],f[1]),mul(f[2],f[3]),mul(f[0],f[2]),mul(f[1],f[3])]
 masks=[]
 for side in range(2):
  used=set(); sub=[]
  for i in range(2):
   z=cluster(g[2*side+i],n//2,side,used,rev);used.update(z);sub.append(z)
  masks.append(sub)
 A,B=masks;assert len(set(sum(A,[])))==n and len(set(sum(B,[])))==n and not set(sum(A,[]))&set(sum(B,[]))
 pals=[];blocks=[]
 for i,j in product(range(2),repeat=2):
  ds=[delta(a,b) for a in A[i] for b in B[j]]; s={norm(z) for z in ds};p=primes[2*i+j];assert all(d%p==0 for d in s) and all(divides(z,f[2*i+j]) for z in ds)
  pals.append(s); blocks.append({'palette':len(s),'vectors':len(set(ds)),'pairs':len(ds),'max_norm':max(s)})
 S=set.union(*pals);return {'count':len(S),'gcd':reduce(gcd,S),'max_norm':max(S),'blocks':blocks,'signs':signs,'reverse':rev,'generators':g,'A':A,'B':B,'spectrum':sorted(S)}
def main():
 results=[]
 for primes in SCOPES:
  for n in SIZES:
   cases=[run(primes,n,(1,)+s,rev) for s in product((1,-1),repeat=3) for rev in (False,True)]
   best=min(cases,key=lambda z:z['count']);results.append({'primes':primes,'n':n,'cases':len(cases),'best':best,'min':best['count'],'max':max(c['count'] for c in cases)})
 print(json.dumps(results,separators=(',',':')))
if __name__=='__main__':main()
