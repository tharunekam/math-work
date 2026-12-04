"""Compute the entire 3-descent-kernel lattice relative to supplied free generators."""
from weighted_seed_control import *
from sympy.matrices.normalforms import hermite_normal_form
from itertools import product
from fractions import Fraction as F

def alpha(D,P):
 if P is None:return F(1)
 x,y=P
 if y==-4*D:return -1/(8*D)
 return y+4*D

def valuations(D,f):
 a=F(f);ps=sorted(set(sy.factorint(2*D.numerator))|set(sy.factorint(D.denominator)))
 sig=[]
 for p in ps:
  num,den=a.numerator,a.denominator;e=0
  while num%p==0:num//=p;e+=1
  while den%p==0:den//=p;e-=1
  if e%3:a/=F(p)**(e%3)
  sig.append(e%3)
 assert root3(a)!=None
 return ps,sig

def compute_kernel(D,B):
 U=(F(0),4*D)
 assert small_mult(U,3) is None
 r=len(B);vec=[valuations(D,alpha(D,P))[1] for P in B+[U]]
 assert any(vec[-1])
 def lift(c):
  lhs=[sum(n*b[j] for n,b in zip(c,vec))%3 for j in range(len(vec[-1]))]
  return next((t for t in range(3) if all((a+t*b)%3==0 for a,b in zip(lhs,vec[-1]))),None)
 residues=[c for c in product((-1,0,1),repeat=r) if lift(c)!=None]
 basis=sy.Matrix.hstack(3*sy.eye(r),*map(sy.Matrix,residues))
 h=hermite_normal_form(basis);assert abs(h.det())*len(residues)==3**r
 h=h.T.lll().T # unimodular reduction; retain exact determinant
 out=[];descr=[]
 for z in range(r):
  c=[int(h[i,z]) for i in range(r)];t=lift(c);assert t!=None
  P=small_mult(U,t)
  for j,n in enumerate(c):
   if n:P=add(P,small_mult(B[j] if n>0 else neg(B[j]),abs(n)))
  assert root3(alpha(D,P))!=None
  out.append(P);descr.append((c,t))
 return out,descr,vec,int(abs(h.det()))
if __name__=='__main__':
 v,D,p0,p1,p2,K,m,*_=seed_model()
 import sys
 if len(sys.argv)>1:
  B=[tuple(map(F,ln.split())) for ln in Path(sys.argv[1]).read_text().splitlines() if ln.strip() and not ln.startswith('#')]
 else:
  G4=(F(133817294987016101005867419785197860,74063303587102199822581412515786801),F(52059599097677103929484366223511324472553315190701608,20156012532566883646446760021631062526066791809988951))
  B=[p0,K[0],K[1],G4]
 assert len(B)==4 and all(y*y==x**3+16*D*D for x,y in B)
 out,lifts,cols,ind=compute_kernel(D,B)
 print('index of projected full kernel relative to free basis',ind)
 print('primes',valuations(D,1)[0]);print('valuations free basis and torsion',cols);print('kernel coordinate columns with torsion',lifts)
 print('mod5 rank',proof(D,out))
 with open('weighted_kernel_model.txt','w') as w:
  print(D,file=w)
  for x,y in [p0,p1,p2]+out:print(x,y,file=w)
