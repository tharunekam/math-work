from sympy.polys.rings import ring
from sympy import GF
def enumerate_at(p,kv):
 F=GF(p);k=F(kv);R,h=ring('h',F);one=R.one
 m=k/(k-4);c=k*k*h*h+(k*k+2*k)*h+2*k+1;H=m*(h+1)-1;V=2*h+1;W=2*H+1
 mono=lambda v:v/v.LC
 roots=[h+1,h+2/k,mono(V),mono(W),mono(c-2)]
 test=R.one
 for g in roots:test*=g
 if test.gcd(test.diff(0)).degree()>0:return None
 squares={F(t*t):F(t) for t in range(1,p)}
 sheets=[one,V,W,V*W]
 def sqrtpoly(D):
  d=D.degree()//2;v=h**d
  for j in range(d-1,-1,-1):v+=h**j*(D-v*v).get((d+j,),F.zero)/2
  return v
 survivors=[];tested=0
 for mask in range(1,32):
  D=R.one
  for i,g in enumerate(roots):
   if mask>>i&1:D*=g
  if D.degree()%2:continue
  a0=sqrtpoly(D);P=R.zero;Q=one;a=a0;f0=one;f1=a;v0=R.zero;v1=one
  while f1.degree()<=28:
   Pn=a*Q-P;Qn=(D-Pn*Pn).exquo(Q)
   if Qn.degree()==0:
    norm=f1*f1-D*v1*v1
    assert norm.degree()==0
    if norm.LC in squares:
     for sign in [-1,1]:
      f=sign*f1/squares[norm.LC];x=(f-3)/4;expr=(1+x)*(1+2*x)*(1+c*x);tested+=1
      for sh in sheets:
       if expr.LC/sh.LC not in squares:continue
       if any(sh.evaluate(h,j) and expr.evaluate(h,j)/sh.evaluate(h,j) not in squares and expr.evaluate(h,j) for j in range(p)):continue
       quot,rem=expr.div(sh)
       if rem:continue
       if quot.degree()%2:continue
       unit=mono(quot);v=sqrtpoly(unit)
       if v*v==unit:survivors.append((mask,[int(x.get((i,),F.zero))%p for i in range(x.degree()+1)]))
   a=(a0+Pn).div(Qn)[0];P,Q=Pn,Qn;f0,f1=f1,a*f1+f0;v0,v1=v1,a*v1+v0
 return tested,survivors
if __name__=='__main__':
 expected={5:[(5,[0,1]),(9,[4,5]),(19,[4,9,4])],
           16:[(5,[0,1]),(9,[6,7]),(19,[15,8,9])]}
 for k,solutions in expected.items():
  actual=enumerate_at(17,k)
  assert actual==(582,solutions),actual
  print('Verified k =',k,'and all 582 signed candidates.')
