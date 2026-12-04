#!/usr/bin/env python3
"""Six selected instances of the size-free mixed-sign theorem, no census."""
import json,math,runpy
from pathlib import Path
ff=runpy.run_path(str(Path(__file__).with_name('slope-nine-small.py')))
base,tr,tower,pwr,AS=(ff[k] for k in ['base','tr','tower','power','AS'])

def solve(m,A,B,other):
 q=2**m;M=q+1;N=q*q-1
 s=next(s for s in range(1,M) if s%A==1 and (s+1)%B==0 and
        all(s%a==b for a,b in other) and math.gcd(s,M)==1)
 d=q-2+(q-1)*((-s-q+2)*pow(q-1,-1,M)%M)
 assert math.gcd(d,N)==1 and A==math.gcd(s-1,M) and B==math.gcd(s+1,M)
 f,K=base(m);c0=next(1<<i for i in range(m) if tr(1<<i,m,K));L=tower(m,K,c0)
 pw=lambda x,i:pwr(x,i,L);iv=lambda x:pw(x,N-1);div=lambda a,b:L(a,iv(b))
 def gen(a):
  for k in range(1,256):
   g=pw(q+k,N//a)
   if all(pw(g,a//p)!=1 for p in ff['primes'](a)):return g
  raise AssertionError
 v=gen(A);z=gen(B);r=div(v,L(v^1,v^1))
 assert r<q and tr(r,m,K)==1
 total=0;yes=[]
 for j in range(1,(B+1)//2):
  u=pw(z,j);a=u^iv(u);assert a<q
  total^=a
  if tr(K(a,r),m,K):yes.append(u)
 assert total==1 and len(yes)%2==1
 u=yes[0];eta=L(u,u);x=div(L(eta,v)^1,L(v^1,v^1))
 t=r^K(eta^iv(eta),K(r,r));assert 0<t<q and tr(t,m,K)==0 and L(x,x^1)==L(eta,t)
 y=AS(t,m,K); xp=pw(x,q);b=pw(t,q-2)
 assert pw(x,d+1)==pw(x^1,d+1)==eta and xp==L(x,div(v,eta))
 xs=[x,x^1,xp,xp^1,y,y^1];vals=[pw(a,d)^pw(a^1,d) for a in xs]
 assert len(set(xs))==6 and vals==[b]*6
 return dict(m=m,modulus=f,tower_constant=c0,A=A,B=B,s=s,d=d,self_inverse=(s*s%M in (1,M-1)),
             v=v,u=u,r=r,t=t,output=b,good_half_roots=len(yes),inputs=xs,derivatives=vals)

cases=[(5,11,3,[]),(6,5,13,[]),(9,19,27,[]),(10,41,5,[(25,4)]),
       (14,29,5,[(113,2)]),(15,11,3,[(9,2),(331,2)])]
if __name__=='__main__': print(json.dumps([solve(*a) for a in cases],indent=2))
