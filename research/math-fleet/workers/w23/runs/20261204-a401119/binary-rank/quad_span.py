"""GF(2)-only certificate for paired fiber size <=2. Coefficient bits go low to high."""
from math import gcd
from pathlib import Path
import json

def rem(x,p):
 n=p.bit_length()-1
 while x.bit_length()>n:x^=p<<(x.bit_length()-n-1)
 return x

def mul(a,b,p):
 v=0
 while b:
  low=b&-b;v^=a<<(low.bit_length()-1);b-=low
 return rem(v,p)

def matrix(n,d,all_chart=None):
 N=1<<(n-1);mod=sum(1<<(1<<i) for i in range(n))
 if all_chart is None:
  s,t=0,1
  for _ in range(d):s,t=t,rem(t^(s<<1),mod)
  P=s
 else:P=all_chart[d]
 piv={}; basis={}
 def eliminate(v,e,rows):
  for j in sorted(rows,reverse=True):
   if v>>j&1:
    w,a=rows[j];v^=w;e^=a
  return v,e
 def insert(v,e,rows):
  v,e=eliminate(v,e,rows)
  if v:rows[v.bit_length()-1]=v,e
  return v!=0
 pool=[];u=1;target=rem(4,mod)
 for i in range(N):
  if not insert(u,0,basis):break
  v=rem(2*u,mod)
  pool.extend([u,v]);insert(u,1<<i,piv);insert(v,1<<(N+i),piv)
  u=mul(u,P,mod)
 residual,aa=eliminate(target,0,piv)
 if residual==0:
  a=aa%2**N;b=aa>>N
  def evaluate(z):
   x=0
   for i in reversed(range(z.bit_length())):x=mul(x,P,mod)^((z>>i)&1)
   return x
  assert evaluate(a)^rem(2*evaluate(b),mod)==target
  return dict(accepted=True,rank=len(piv),N=N,minpoly_degree=len(basis),A=hex(a),B=hex(b))
 j=residual.bit_length()-1
 F=sum(((eliminate(1<<i,0,piv)[0]>>j)&1)<<i for i in range(N))
 assert all(((F&u).bit_count()%2)==0 for u in pool) and (F&target).bit_count()%2==1
 return dict(accepted=False,rank=len(piv),N=N,minpoly_degree=len(basis),dual=hex(F))

def field(n):
 Q=2**n;M=Q-1
 for red in range(1,Q,2):
  lg=[0]*Q;E=[];x=1
  while True:
   lg[x]=len(E);E.append(x);x<<=1
   if x&Q:x^=Q|red
   if x==1 or len(E)>=M:break
  if len(E)==M and x==1:return lg,E

def check():
 out={}
 for n in range(2,10):
  q=1<<n;M=q-1;mod=sum(1<<(1<<i) for i in range(n))
  lg,E=field(n)
  seq=[0,1]
  for _ in range(M):seq.append(rem(seq[-1]^2*seq[-2],mod))
  reps={min((d<<j)%M for j in range(n)) for d in range(1,M) if gcd(d,M)==1}
  kept=[];samp=[]
  for d in sorted(reps):
   c=matrix(n,d,seq);hist=[0]*q
   for x in range(0,q,2):
    y=E[(lg[x]*d)%M] if x else 0
    hist[y^E[(lg[x^1]*d)%M]]+=2
   delta=max(hist)
   assert c['accepted']==(delta<=4),(n,d,delta,c)
   assert c['rank']==sum(min(2,j//2) for j in hist)
   assert c['minpoly_degree']==sum(j>0 for j in hist)
   if c['accepted']:kept.append(d)
   if len(samp)<4 or d==M//2:samp.append(dict(d=d,delta=delta,**c))
  out[n]=dict(unit_orbits_checked=len(reps),at_most_four_representatives=kept,examples=samp)
 return out
if __name__=='__main__':
 v=check();print(json.dumps(v,indent=2))
