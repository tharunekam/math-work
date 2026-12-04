from weighted_four import *
from math import gcd
def modval(q,p):
 return q.numerator*pow(q.denominator,-1,p)%p
def addm(P,Q,p):
 if P is None:return Q
 if Q is None:return P
 x,y=P;a,b=Q
 if x==a and (y+b)%p==0:return None
 slope=(3*x*x*pow(2*y,-1,p) if x==a else (b-y)*pow(a-x,-1,p))%p
 X=(slope*slope-x-a)%p
 return X,(slope*(x-X)-y)%p
def mulm(P,k,p):
 R=None
 while k:
  if k&1:R=addm(R,P,p)
  P=addm(P,P,p);k//=2
 return R
def rankrows(rows,ell):
 A=[r[:] for r in rows];i=0
 for j in range(len(A[0])):
  k=next((h for h in range(i,len(A)) if A[h][j]%ell),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];a=A[i][j]%ell
  A[i]=[v*pow(a,-1,ell)%ell for v in A[i]]
  for k in range(i+1,len(A)):
   c=A[k][j]%ell;A[k]=[(b-c*z)%ell for b,z in zip(A[k],A[i])]
  i+=1
 return i
def proof(D,G,ell=5):
 rows=[];rank=0;prs=[]
 for p in sy.primerange(5,15000):
  p=int(p)
  if p%3!=2 or (p+1)%ell or (p+1)%(ell*ell)==0 or D.numerator%p==0 or D.denominator%p==0:continue
  qs=[]
  for x,y in G:
   P=None if x.denominator%p==0 else (modval(x,p),modval(y,p))
   qs.append(mulm(P,(p+1)//ell,p))
  H=next((z for z in qs if z is not None),None)
  if H is None:continue
  cyc=[mulm(H,n,p) for n in range(ell)]
  row=[cyc.index(z) for z in qs]
  r=rankrows(rows+[row],ell)
  if r>rank:
   rows.append(row);prs.append(p);rank=r
  if r==len(G):break
 return prs,rows,rank
if __name__=='__main__':
 v,D,p0,K=seed_parameters([F(9),F(1),F(183,14)],[F(12),F(10),F(207,14)])
 oms=[('475825098112/93366756675','1757853362416476416/148241667409381125'),('169662679548544/36915434150625','249639276806065922444032/24323949639074172515625')]
 C=-v
 GG=[(C*C*F(x),C**3*F(y)) for x,y in oms]
 for gp in GG:assert gp[1]**2==gp[0]**3+16*D**2
 print('natural',proof(D,K))
 for j in range(2):print('plus',j,proof(D,K+[small_mult(GG[j],3)]))
 print('overcomplete',proof(D,K+[small_mult(q,3) for q in GG]))
