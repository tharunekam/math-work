from fractions import Fraction as F
from math import isqrt
from collections import Counter

def spf(L):
 a=list(range(L+1))
 for p in range(2,isqrt(L)+1):
  if a[p]==p:
   for j in range(p*p,L+1,p):
    if a[j]==j:a[j]=p
 return a

def allowed(L):
 a={}; sp=spf(L+1)
 for p in range(7,L+1,2):
  if sp[p]!=p or p==53:continue
  fs=Counter();n=p+1
  while n>1:k=sp[n];fs[k]+=1;n//=k
  b=fs.pop(2);s=fs.pop(53,0)
  if not all(k in a and v==1 for k,v in fs.items()):continue
  cl={p}
  for k in fs:
   if cl & a[k][3]:break
   cl |= a[k][3]
  else:a[p]=(b,s,tuple(fs),cl)
 return a

def analyze(L,Dmax,r):
 a=allowed(L); ps=list(a); idx={p:i for i,p in enumerate(ps)}
 Eall=F(1)
 for p in ps:Eall*=F(p+1,p)
 eps=1+F(1,53**10); tail=F(L+2,L+1); P=34359738370; root=F(P+1,P)**r
 cs=[]
 for p,(b,s,ch,cl) in a.items():
  w=sum(a[k][0] for k in cl); prod=F(1); mask=0
  for k in cl:prod*=F(k+1,k);mask|=1<<idx[k]
  cs.append((p,w,prod,mask))
 print('L',L,'allowed',len(a),'Eall',float(Eall),'r',r,flush=True)
 for D in range(1,Dmax+1):
  m=53**D; B=max(2*r,m.bit_length()-1); survivors=[]
  while F(2**(B+1),m)<=eps*F(8,7)**B:
   t=F(2**(B+1),m);B0=B;B+=1
   if t>eps*Eall*tail**B0:continue
   cap=B0-r; bounds=[eps*root*tail**(cap-w) for w in range(cap+1)]
   cand=[x for x in cs if x[1]<=cap and x[2]<=t]; n=len(cand); visited=0; possible=[]
   def dfs(start, mask, w, prod, roots):
    nonlocal visited
    visited+=1
    if prod*bounds[w]>=t:
     possible.append((roots,w,float(prod),float(prod*bounds[w])))
     return True
    for j in range(start,n):
     p,v,f,z=cand[j]
     if w+v<=cap and not (mask&z) and prod*f<=t:
      if dfs(j+1,mask|z,w+v,prod*f,roots+(p,)):return True
    return False
   found=dfs(0,0,0,F(1),())
   print(' D',D,'B',B0,'target',float(t),'candidates',n,'visited',visited,'survivor',possible[:1],flush=True)
   if found:survivors.append(B0)
  print('D',D,'possible',survivors,flush=True)
  assert bool(survivors) == (D == 12)
for r in (2,4):analyze(100000,12,r)
