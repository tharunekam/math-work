"""Reproduce both branch tables in a fixed binary polynomial basis; no theorem oracle."""
import json
from pathlib import Path
from math import isqrt
def factors(k):
 out=[]
 for p in range(2,isqrt(k)+1):
  if k%p==0:
   out.append(p)
   while k%p==0:k//=p
 if k>1:out.append(k)
 return out
def gf(n):
 Q=2**n; M=Q-1
 for red in range(1,Q,2):
  def mul(x,y):
   v=0
   while y:
    if y&1:v^=x
    x<<=1
    if x&Q:x^=Q|red
    y>>=1
   return v
  def pw(x,e):
   v=1
   while e:
    if e&1:v=mul(v,x)
    x=mul(x,x);e>>=1
   return v
  if pw(2,M)==1 and all(pw(2,M//p)!=1 for p in factors(M)):return mul,pw,Q|red
 raise AssertionError()
def chart(j):
 a,b=0,1
 for _ in range(j):a,b=b,b^(a<<1)
 return a
def evalp(c,x,mul):
 v=0
 for i in reversed(range(c.bit_length())):v=mul(v,x)^((c>>i)&1)
 return v
def hasse(c,d):return sum(1<<(i-d) for i in range(d,c.bit_length()) if (c>>i)&1 and (i&d)==d)
memo={};out=[]
for h in range(3,71,2):
 s=next((k for k in range(1,13) if (2**k+1)%h==0),None)
 if s is None:continue
 n=2*s;M=2**n-1
 if n not in memo:memo[n]=gf(n)
 mul,pw,red=memo[n]
 p1,p2=chart(2*h+1),chart(2*h-1)
 neg=sum(1<<(2*h-1-i) for i in range(p2.bit_length()) if (p2>>i)&1)
 assert p1.bit_length()-1==h and neg.bit_length()-1==2*h-1
 assert (neg&(-neg)).bit_length()-1==h
 vals=set();inv=lambda x:pw(x,M-1)
 for j in range(1,h):
  z=pw(2,(M//h)*j);u=z^inv(z);t=inv(u)
  B=pw(z^1,2*h)
  assert evalp(neg,u,mul)==B and evalp(p1,t,mul)==inv(B)
  for poly,a in [(neg,u),(p1,t)]:
   assert evalp(hasse(poly,1),a,mul)==0 and evalp(hasse(poly,2),a,mul)!=0
  vals.add(B)
 assert len(vals)==(h-1)//2
 out.append(dict(h=h,s=s,extension_degree=n,modulus=red,negative_power=1-2*h,positive_power=2*h+1,distinct_branch_values=len(vals)))
print(json.dumps(out,indent=2))
