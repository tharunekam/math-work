from fractions import Fraction as F
from math import isqrt
from collections import Counter

def factors(n):
 r=[]
 for d in range(2,isqrt(n)+1):
  if d*d>n:break
  while n%d==0:r.append(d);n//=d
 if n>1:r.append(n)
 return r

def allowable(L):
 a={}
 for p in range(7,L+1,2):
  if p==53 or any(p%d==0 for d in range(3,isqrt(p)+1,2)):continue
  f=factors(p+1); b=f.count(2); c=tuple(q for q in f if q not in (2,53))
  if len(set(c))!=len(c) or any(q not in a for q in c):continue
  # Flatten and count ordinary descendants, independently from root-mask union.
  walk=[p]
  for q in c:walk+=a[q][2]
  if len(walk)!=len(set(walk)):continue
  a[p]=(b,c,walk)
 return a
L=100000; a=allowable(L); ps=list(a); ids={p:i for i,p in enumerate(ps)}; masks={p:sum(1<<ids[q] for q in a[p][1]) for p in ps}; print('count',len(a),flush=True)
eps=F(53**10+1,53**10); Eall=F(1)
for p in ps:Eall*=F(p+1,p)
tail=F(L+2,L+1); P=34359738370
for r in (2,4):
 root=F(P+1,P)**r
 for D in range(1,12):
  # bound B from 2*(7/4)^B <= 53^D eps, then enumerate every B.
  maxB=0
  while 2*F(7,4)**(maxB+1)<=53**D*eps:maxB+=1
  survivors=[]
  for B in range(2*r,maxB+1):
   target=F(2**(B+1),53**D)
   if target<=1 or target>eps*Eall*tail**B:continue
   cap=B-r; bounds=[eps*root*tail**(cap-w) for w in range(cap+1)]
   # Exclude p only if no possible combination can reach target, but use a simple safe upper bound.
   remaining=[F(1)]*(len(ps)+1)
   for i in range(len(ps)-1,-1,-1):remaining[i]=remaining[i+1]*F(ps[i]+1,ps[i])
   count=[0]
   def rec(i, selected, used, w, E):
    count[0]+=1
    if E*bounds[w]*remaining[i]<target:return False
    if E*bounds[w]>=target:return True
    if i==len(ps):return False
    p=ps[i]; b=a[p][0]; children=masks[p]
    if w+b<=cap and children&selected==children and not (children&used):
     q=E*F(p+1,p)
     if q<=target and rec(i+1,selected|(1<<i),used|children,w+b,q):return True
    return rec(i+1,selected,used,w,E)
   ok=rec(0,0,0,0,F(1));print(r,D,B,'visited',count[0],'ok',ok,flush=True)
   if ok:survivors.append(B)
  print('independent',r,D,survivors,flush=True)
  assert not survivors
