from bases import *
from sympy import primerange
def plus(P,Q,p):
 if P is None:return Q
 if Q is None:return P
 a,b=P;x,y=Q
 if a==x and (b+y)%p==0:return None
 m=(3*a*a*pow(2*b,-1,p) if a==x else (b-y)*pow(a-x,-1,p))%p
 t=(m*m-a-x)%p;return t,(m*(a-t)-b)%p
def times(P,k,p):
 W=None
 while k:
  if k%2:W=plus(W,P,p)
  k//=2
  if k:P=plus(P,P,p)
 return W
def rank(a):return DomainMatrix.from_Matrix(Matrix(a)).convert_to(GF(3)).rank() if a else 0
for r,d in ds.items():
 q=json.loads((h/f'base{r}.json').read_text());G=[(4*F(x),8*F(y)+(4 if d%2 else 0)) for x,y in data[str(d)]]+[(F(0),F(4*d))]
 rows=[];rec=[]
 for p,z in zip(q['primes'],zip(*q['alpha'])):
  if rank(rows+[z])>len(rows):rows.append(z);rec.append(('descent',p,z))
 for pp in primerange(5,1500):
  p=int(pp)
  if p%3!=2 or (p+1)%9==0 or d%p==0:continue
  R=[(tuple(a.numerator*pow(a.denominator,-1,p)%p for a in P) if P[0].denominator%p else None) for P in G];W=[times(P,(p+1)//3,p) for P in R];T=W[-1];assert T is not None
  vals=[None,T,plus(T,T,p)];v=[vals.index(P) for P in W]
  if rank(rows+[v])>len(rows):rows.append(v);rec.append(('good',p,v))
  if len(rows)==r+1:break
 assert len(rows)==r+1
 print('rank',r,'mod-three independent rows and det',rec,int(Matrix(rows).det())%3)
