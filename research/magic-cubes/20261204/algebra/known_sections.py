from reznick_grid import *
from itertools import combinations_with_replacement as comb
from pathlib import Path
def cubert(expr):
 n,d=s.fraction(s.factor(expr))
 def rt(n):
  c,fac=s.factor_list(n)
  assert all(v%3==0 for _,v in fac)
  return s.real_root(c,3)*s.prod(h**(v//3) for h,v in fac)
 return s.factor(rt(n)/rt(d))
def candidates(i,j):
 H=s.cancel((1-u*u)**3*(C(4)-C(i)-C(j))/(u if (i,j) in ((1,7),(2,8)) else 1))
 a=-s.Integer(1) if i==1 else s.Integer(1)
 b=-a/3
 k=(u+1)/(u-1)*(1 if j==7 else -1)
 z=[a,b,k,-k/3]
 v=[cubert(H.subs(t,h)) for h in z]
 return H,z,v
def residual(H,z,v,m):
 def jet(n):
  if v[n]==0:raise ZeroDivisionError
  der=s.cancel(s.diff(H,t).subs(t,z[n])/(3*v[n]**2));dd=s.cancel((s.diff(H,t,2).subs(t,z[n])-6*v[n]*der**2)/(6*v[n]**2))
  return der,dd
 a,b,c=m
 if a==b==c:
  d,dd=jet(a); q=v[a]+(t-z[a])*d+(t-z[a])**2*dd
 elif a==b or b==c:
  n,j=(a,c) if a==b else (b,a)
  d,_=jet(n); q=v[n]+d*(t-z[n])+(v[j]-v[n]-d*(z[j]-z[n]))/(z[j]-z[n])**2*(t-z[n])**2
 else:
  q=sum(v[n]*s.prod((t-z[j])/(z[n]-z[j]) for j in m if j!=n) for n in m)
 return s.factor((s.expand(q)**3-H)/s.prod(t-z[n] for n in m))
if __name__=='__main__':
 for i in [1,2]:
  for j in [7,8]:
   H,Z,V=candidates(i,j)
   print('branch',i,j, 'base',list(zip(Z,V)),flush=True)
   for lam in [2,s.Rational(5,4)]:
    w=lam**3; h=H.subs(u,w);z=[f.subs(u,w) for f in Z];v=[f.subs(u,w) for f in V]
    for m in comb(range(4),3):
     res=residual(h,z,v,m)
     factors=s.factor_list(res)[1]; roots=[-s.Poly(f,t).TC()/s.Poly(f,t).LC() for f,e in factors if s.degree(f,t)==1]
     print(lam,m,[s.degree(f,t) for f,e in factors],[r for r in roots if r not in z],flush=True)
