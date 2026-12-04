from reznick_grid import *
import itertools,time
H=s.cancel((1-u*u)**3*(C(4)-C(1)-C(7))/u)
t0=-s.Integer(1)
t1=s.Rational(1,3)
def jets(z):
 a=s.factor(H.subs(t,z))
 const,pairs=s.factor_list(a);root=s.real_root(const,3)*s.prod(f**(n//3) for f,n in pairs)
 assert s.factor(a-root**3)==0
 der=s.factor(s.diff(H,t).subs(t,z)/(3*root**2))
 dd=s.factor((s.diff(H,t,2).subs(t,z)-6*root*der**2)/(6*root**2))
 return [root,der,dd]
p0=jets(t0);p1=jets(t1)
for m in range(4):
 n=3-m
 if m==0:q=sum(p1[i]*(t-t1)**i for i in range(3))
 elif m==3:q=sum(p0[i]*(t-t0)**i for i in range(3))
 else:
  z,v,zz,vv=(t0,p0,t1,p1) if m==2 else (t1,p1,t0,p0)
  q=v[0]+v[1]*(t-z)+(vv[0]-v[0]-v[1]*(zz-z))/(zz-z)**2*(t-z)**2
 q=s.factor(q)
 num,den=s.fraction(q)
 print('start',m,'degrees q',s.degree(num,u),s.degree(den,u),flush=True)
 resid=s.cancel((num**3-den**3*H)/((t-t0)**m*(t-t1)**n))
 print('resid factors',[(s.degree(f,t),s.degree(f,u),e) for f,e in s.factor_list(resid)[1]],flush=True)
