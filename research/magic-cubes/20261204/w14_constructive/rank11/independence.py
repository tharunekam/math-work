"""Independence in E(Q)/5 via 11 exact finite-field linear functionals."""
from data import *
def add(P,Q,p):
 if P is None:return Q
 if Q is None:return P
 x,y=P;z,t=Q
 if x==z and (t+y)%p==0:return None
 m=(3*x*x*pow(2*y,-1,p) if x==z else (t-y)*pow(z-x,-1,p))%p
 u=(m*m-x-z)%p;return u,(m*(x-u)-y)%p
def mul(P,n,p):
 q=None
 while n:
  if n&1:q=add(q,P,p)
  n//=2
  if n:P=add(P,P,p)
 return q
rows=[]
for p0 in primerange(7,6000):
 p=int(p0)
 if d%p==0 or p%3!=2 or (p+1)%5 or (p+1)%25==0:continue
 def mod(x):return x.numerator*pow(x.denominator,-1,p)%p
 q=[mul(tuple(map(mod,P)),(p+1)//5,p) for P in G]
 g=next((v for v in q if v),None)
 if not g:continue
 h=[mul(g,n,p) for n in range(5)];assert mul(g,5,p) is None
 row=list(map(h.index,q))
 if DomainMatrix.from_Matrix(Matrix(rows+[row])).convert_to(GF(5)).rank()>len(rows):
  rows.append(row);print(p,row)
 if len(rows)==11:break
det=int(Matrix(rows).det())%5;assert det and d%11 and (11+1)%5
print('mod-five determinant',det,'good reduction at 11 has size 12')
