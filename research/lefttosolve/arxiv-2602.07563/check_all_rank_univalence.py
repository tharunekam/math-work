"""Outward-interval proof of injectivity on the first-pole gap for EVERY square size.
Rational coefficients in eta=1/(k-2). The regularized final row avoids
dependency inflation at t=1. This script does not test isolated complex points.
"""
from fractions import Fraction as F
import json,sys,time
from pathlib import Path
N=108
Q=2**128
M=5832
R=F(6,5)
def dn(x):return (x.numerator*Q)//x.denominator
def up(x):return -((-x.numerator*Q)//x.denominator)
def bnd(a,b=None):return dn(a),up(a if b is None else b)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def divi(a,u):return a[0]//u,-((-a[1])//u)
def mult(a,b): # interval a nonnegative, b signed
 assert a[0]>=0
 return ((a[0] if b[0]>=0 else a[1])*b[0])//Q, -((-((a[1] if b[1]>=0 else a[0])*b[1]))//Q)
def rng(k,eta,s,d):
 l,h=eta
 f=lambda c: (min(1+c*l,1+c*h),max(1+c*l,1+c*h))
 al,ah=f(2-s-d);bl,bh=f(2-s);cl,ch=f(3-s-d)
 assert min(al,bl,cl)>=0
 return bnd(al,ah),bnd(bl,bh),bnd(bl*cl/(1+2*h),bh*ch/(1+2*l))
def cert(k,eta):
 zero=(0,0);one=(Q,Q)
 pm1={};p={(s,0):one for s in range(2,min(N+1,k-1)+1)}
 H={0:one};c=[one]
 scales={(s,d):rng(k,eta,s,d) for s in range(1,min(k,N+2)) for d in range(1,min(k-s,N+1-s)+1)}
 for r in range(1,N+1):
  P={};hs={}
  if r==1:hs[0]=(-Q,-Q)
  for s in range(2,min(k-1,N-r+1)+1):
   for d in range(1,min(k-s,r)+1):
    a,b,f=scales[s,d]
    P[s,d]=divi(sub(sub(mult(a,p.get((s,d),zero)),mult(b,p.get((s+1,d),zero))),mult(f,p.get((s,d-1),zero))),s*d)
  for d in range(1,min(k-1,r)+1):
   a,b,f=scales[1,d]
   if d==1:
    res=sub(zero,mult(b,p.get((2,1),zero)))
    hs[d]=sub(res,f) if r==1 else res
   else:
    hs[d]=divi(sub(sub(mult(a,H.get(d,zero)),mult(b,sub(p.get((2,d),zero),pm1.get((2,d),zero)))),mult(f,H.get(d-1,zero))),d)
  c.append((sum(x[0] for x in hs.values()),sum(x[1] for x in hs.values())))
  pm1,p,H=p,P,hs
 rat=lambda v:F(v,Q)
 assert c[3][1]<0
 # The real part of h1+2h2*w+3h3*w² on the circle is increasing in Re(w).
 assert 2*c[2][0]+12*c[3][0]>0,(k,eta,'derivative quadratic')
 three=rat(c[1][1]+2*c[2][1]+3*c[3][1]);tail=rat(sum(j*max(-a,b) for j,(a,b) in enumerate(c) if j>=4))
 u=1/R
 err=M*u**(N+1)*((N+1)/(1-u)+u/(1-u)**2)
 return three,tail,err,three+tail+err
def run():
 boxes=[];allr=[]
 for k in range(3,N+2):
  a=F(1,k-2);res=cert(k,(a,a));allr.append((k,res[-1]));assert res[-1]<-F(1,4),(k,res)
 print('all finite ranks 3 through',N+1,'passed',flush=True)
 todo=[(F(0),F(1,N))] # k>=N+2; supports include the entire Taylor dependency cone.
 while todo:
  l,h=todo.pop()
  try:r=cert(N+2,(l,h));passed=r[-1]<-F(1,4)
  except AssertionError:passed=False
  if passed:boxes.append((l,h,r[-1]))
  else:
   assert h-l>F(1,2**20),(l,h)
   mid=(l+h)/2;todo.extend([(l,mid),(mid,h)])
 worst=max([x[1] for x in allr]+[x[-1] for x in boxes])
 out={'ranks_enumerated':[3,N+1],'continuous_remainder':'eta=1/(k-2) from 0 to 1/'+str(N),
 'complete_parameter_intervals':[(str(a),str(b)) for a,b,_ in sorted(boxes)],'order':N,'fixed_point_bits':128,
 'analytic_bound_input':M,'cauchy_radius':'6/5','univalence':'Re H_k prime < -1/4 on entire closed unit disk; k>=3',
 'worst_upper_bound':str(worst),'worst_upper_decimal':float(worst)}
 print(json.dumps(out,indent=2));Path(__file__).with_name('ALL_RANK_UNIVALENCE.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
 if '--one' in sys.argv:
  for k in (3,5,20,109,110):
   x=F(1,k-2);r=cert(k,((F(0) if k==110 else x),x));print(k,[float(v) for v in r],flush=True)
 else:run()
