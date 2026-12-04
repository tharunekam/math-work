"""Force local linear conditions on ternary cubic covers and reduce their lattices."""
from math import gcd
from functools import reduce
from itertools import product
import sys
import sympy as S
def plus(a,b,n=1):return tuple(i+n*j for i,j in zip(a,b))
def val(c,v):
 x,y,z=v
 return c[0]*x**3+c[1]*x*x*y+c[2]*x*x*z+c[3]*x*y*y+c[4]*x*y*z+c[5]*x*z*z+c[6]*y**3+c[7]*y*y*z+c[8]*y*z*z+c[9]*z**3
def change(c,V):
 a,b,d=V;A,B,C=(val(c,v) for v in V)
 def mix(u,v,p,q):
  t=val(c,plus(u,v));s=val(c,plus(u,v,-1));return (t-s)//2-q,(t+s)//2-p
 ab,ba=mix(a,b,A,B);ac,ca=mix(a,d,A,C);bc,cb=mix(b,d,B,C)
 abc=val(c,plus(plus(a,b),d))-sum((A,B,C,ab,ba,ac,ca,bc,cb))
 return [A,ab,ac,ba,abc,ca,B,bc,cb,C]
def gradients(c,v):
 a,b,d,e,f,g,h,i,j,k=c;x,y,z=v
 return [3*a*x*x+2*b*x*y+2*d*x*z+e*y*y+f*y*z+g*z*z,
         b*x*x+2*e*x*y+f*x*z+3*h*y*y+2*i*y*z+j*z*z,
         d*x*x+f*x*y+2*g*x*z+i*y*y+2*j*y*z+3*k*z*z]
I=[(1,0,0),(0,1,0),(0,0,1)]
def rowbasis(rows,p):
 R=[]
 for r in rows:
  r=[a%p for a in r]
  for pivot,v in R:r=[(x-r[pivot]*y)%p for x,y in zip(r,v)]
  if any(r):
   pivot=next(i for i,a in enumerate(r) if a); inv=pow(r[pivot],-1,p)
   R.append((pivot,[a*inv%p for a in r]))
 return [v for _,v in R]
def conditions(c,p,allsplit=False):
 base=rowbasis([gradients(c,v) for v in I+[plus(I[i],I[j]) for i in range(3) for j in range(i)]],p)
 if len(base)==3:return [],'three'
 if len(base)==1:return base,'line'
 if len(base)!=2:raise ValueError("zero form")
 dual=S.Matrix(rowbasis(base+I,p))
 if dual.det()%p==0:raise ValueError("basis")
 u,v=tuple(map(int,dual.inv_mod(p)[:,0])),tuple(map(int,dual.inv_mod(p)[:,1]))
 # rowbasis(base+I) leaves base unchanged, because they were already in echelon order.
 g=change(c,(u,v,(0,0,0)));g0,g1,g2,g3=g[0],g[1],g[3],g[6]
 rs=[t for t in range(p) if ((g0*t+g1)*t*t+g2*t+g3)%p==0]
 lines=[plus(base[0],base[1],-t) for t in rs]+([base[1]] if not g0%p else [])
 if not lines:return base,'point'
 if len(lines)==1:return lines,'line'
 return (lines if allsplit else []),'split'
def lat(V,rows,p):
 J=S.Matrix(V).T
 for r in rows:
  t=list(S.Matrix([r])*J);a=next(i for i in range(3) if t[i]%p); inv=pow(int(t[a])%p,-1,p)
  U=S.eye(3);U[a,a]=p
  for j in range(3):
   if j!=a:U[a,j]=(-t[j]*inv)%p
  J=J*U
 return list(map(tuple,J.T.lll().tolist()))
def main():
 for line in sys.stdin:
  t,m,n,*c=map(int,line.split());V=I;dead=False;data=[]
  for p in [7,31,61,193,1063,3331,4483]:
   oldV=V
   for step in range(7):
    cc=change(c,V);g=reduce(gcd,cc);c0=[int(k//g) for k in cc];rows,why=conditions(c0,p)
    if not rows:break
    # Compute the constrained lattice relative to current basis.
    U=lat(I,rows,p);V=list(map(tuple,(S.Matrix(U)*S.Matrix(V)).lll().tolist()))
    if all(x%p==0 for v in V for x in v):dead=True;break
   if dead:break
   data.append((p,step,why))
  print('local',t,m,n,'empty at',p if dead else 0,'steps',data,file=sys.stderr)
  if dead:continue
  cc=change(c,V);g=reduce(gcd,cc)
  print(t,m,n,*[k//g for k in cc])
  print('lift',t,m,n,V,file=sys.stderr)
if __name__=='__main__':main()
