"""Invert the complete cubic-descent kernel of each published weighted subgroup."""
from fractions import Fraction as F
from pathlib import Path
from sympy import Matrix,GF,factorint
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import hermite_normal_form
import sys,json,subprocess
h=Path(__file__).resolve().parent;root=h.parent.parent
sys.path.insert(0,str(h.parent));from weighted_completion_verify import add,mul,rc
data=json.loads((root/'algebra/highrank_points.json').read_text())
ds={7:1144421889,9:349043376293530,10:137006962414679910}
def lin(G,c):
 P=None
 for q,n in zip(G,c,strict=True):
  if n:P=add(P,mul(q,int(n)))
 return P
def go(rank):
 D=ds[rank];G=[(4*F(x),8*F(y)+(4 if D%2 else 0)) for x,y in data[str(D)]];T=(F(0),F(4*D));ps=sorted(map(int,factorint(D)))
 assert len(G)==rank and all(y*y==x**3+16*D*D for x,y in G+[T])
 def vals(z):
  t=abs(z.numerator*z.denominator**2);v=[]
  for p in ps:
   e=0
   while t%p==0:t//=p;e+=1
   v.append(e%3)
  assert rc(F(t)) is not None
  return v
 M=Matrix([vals(y+4*D) for x,y in G+[T]]).T
 Z=DomainMatrix.from_Matrix(M).convert_to(GF(3));N=Matrix(Z.nullspace().to_Matrix().tolist());H=hermite_normal_form((3*Matrix.eye(rank)).row_join(N[:,:rank].T)).T.lll()
 assert abs(H.det())==3**(Z.rank()-1)
 B=[];ts=[]
 for v in H.tolist():
  t=next(t for t in (0,1,-1) if all(i%3==0 for i in M*Matrix([*v,t])));ts.append(t)
  X,Y=lin(G+[T],v+[t]);r,s=rc(Y+4*D),rc(Y-4*D);assert r*s==X
  x=24*D/(r-s);y=36*D*(r+s)/(r-s);b=-432*D*D
  assert y*y==x**3+b and ((x+4*b/x**2)/9,y*(1-8*b/x**3)/27)==(X,Y)
  B.append((x,y))
 ar=lambda v:'['+','.join('['+','.join(str(x) for x in row)+']' for row in v)+']'
 (h/f'base{rank}.json').write_text(json.dumps(dict(D=D,weighted_model='Y^2=X^3+16D^2',primes=ps,alpha=[[int(a) for a in row] for row in M.T.tolist()],coeff=[[int(a) for a in row] for row in H.tolist()],tors=ts,ordinary=[[str(a) for a in row] for row in B],published_forward_image_index=3**rank//abs(int(H.det()))),indent=1)+'\n')
 (h/f'gram{rank}.gp').write_text(f'D={D};P={ar(B)};E=ellinit([0,-432*D^2]);A=ellheightmatrix(E,P);M=round(10^6*A);U=qflllgram(M);Q=U~*M*U;print(U);print(Q);print("det basis ",matdet(U)," regulator ",matdet(A));forstep(k=50,110,10,print(k," ",qfminim(Q,k*10^6,0,2)[1]));quit;\n')
 print('rank',rank,'alpha rank',Z.rank(),'kernel basis index',abs(H.det()),'ordinary enlargement of old forward image',3**rank//abs(int(H.det())),flush=True)
if __name__=='__main__':
 for r in (7,9,10):go(r)
