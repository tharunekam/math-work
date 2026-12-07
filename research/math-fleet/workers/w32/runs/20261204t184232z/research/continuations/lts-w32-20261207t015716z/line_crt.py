from itertools import product
from math import gcd,isqrt,prod
from random import Random
import json

def norm(d):return d[0]*d[0]+d[1]*d[1]
def dot(u,d):return u[0]*d[0]+u[1]*d[1]
def prime(p):return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def factors(n):
 out=[];q=2
 while q*q<=n:
  if n%q==0:
   out.append(q)
   while n%q==0:n//=q
  q+=1
 if n>1:out.append(n)
 return out
def crt(rows):
 M=prod(p for p,rs in rows); coeffs=[(M//p)*pow(M//p,-1,p) for p,rs in rows]
 return M,coeffs
def run(n,u,style):
 A=[(i%4,i//4) for i in range(n)]
 B=[(i%3,i//3) for i in range(n)] if style==0 else [(i%4,2*(i//4)+1) for i in range(n)]
 D={(x-a,y-b) for a,b in A for x,y in B}; a=norm(u)
 labels={ (dot(u,d),norm(d)):d for d in D}; ls=sorted(labels); b,c=ls[0]; B0,C0=ls[1]; db=B0-b;dc=C0-c
 C=a*dc*dc-4*b*db*dc+4*c*db*db
 assert C==norm((2*db*labels[ls[0]][0]-dc*u[0],2*db*labels[ls[0]][1]-dc*u[1]))>0
 qs=factors(C); rows=[]
 for q in qs:
  good=[t for t in range(q) if any((a*t*t+2*b*t+c)%q for b,c in ls)]
  if not good:return dict(n=n,u=u,style=style,forced=q)
  rows.append((q,good))
 blocks=[];last=0
 for start in (101,1009,10007):
  p=max(start,last*4);p+=(1-p)%4;block=[]
  for b,c in ls:
   while not (prime(p) and a%p and C%p):p+=4
   r=next(r for r in range(1,p) if r*r%p==p-1)
   x,y=labels[b,c]
   roots=sorted({(-(x+s*r*y)*pow((u[0]+s*r*u[1])%p,-1,p))%p for s in (-1,1)})
   assert all((a*t*t+2*b*t+c)%p==0 for t in roots)
   rows.append((p,roots));block.append(p);last=p;p+=4
  blocks.append(block)
 M,coeff=crt(rows);P=prod(p for block in blocks for p in block);rng=Random(n*100+u[0]*7+u[1]+style)
 bound=max(norm(d) for d in D)+max(abs(x)+abs(y) for x,y in D)+1
 best=None
 for trial in range(128):
  t=sum(z*rng.choice(rs) for z,(p,rs) in zip(coeff,rows))%M;t=t-M if 2*t>M else t
  if abs(t)<=bound:continue
  if best is None or abs(t)<abs(best):best=t
 assert best is not None;t=best
 BB=[(x+t*u[0],y+t*u[1]) for x,y in B];pal=set();g=0;hist={}
 assert len(set(A+BB))==2*n
 for x,y in A:
  for z,w in BB:
   v=(z-x)**2+(w-y)**2;assert v>0
   assert all(any(v%p==0 for p in block) for block in blocks)
   g=gcd(g,v);pal.add(v);hist[v]=hist.get(v,0)+1
 assert len(pal)==len(ls) and g==1 and len(pal)>=n
 # Independent calculation from actual difference offsets and split-coordinate products.
 assert pal=={a*t*t+2*b*t+c for b,c in ls}
 for d in D:
  v=norm((t*u[0]+d[0],t*u[1]+d[1]));assert C%gcd(v,C)==0
 return dict(n=n,u=u,style=style,K=len(pal),offsets=len(D),resultant=C,avoid=qs,blocks=blocks,t=str(t),P_digits=len(str(P)),ratio=float(abs(t)*max(map(abs,u))/P),gcd=g,pairs=n*n)
if __name__=='__main__':
 out=[run(n,u,s) for n,u,s in product((4,8,12,16),((1,0),(1,1),(2,1),(3,2)),(0,1))]
 print(json.dumps(out,indent=2))
