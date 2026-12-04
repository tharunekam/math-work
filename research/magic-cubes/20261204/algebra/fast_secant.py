from known_sections import *
H,z,v=candidates(1,7)
Hz=[s.factor(s.diff(H,t).subs(t,s0)/(3*p**2)) for s0,p in zip(z,v)]
for m in [(0,1,2),(0,0,3),(0,3,3),(1,1,2),(1,2,2)]:
 a,b,c=m
 if a==b or b==c:
  n,j=(a,c) if a==b else (b,a)
  d=Hz[n]; q=v[n]+d*(t-z[n])+(v[j]-v[n]-d*(z[j]-z[n]))/(z[j]-z[n])**2*(t-z[n])**2
 else:q=sum(v[n]*s.prod((t-z[j])/(z[n]-z[j]) for j in m if j!=n) for n in m)
 q=s.factor(q);num,den=s.fraction(q)
 print('q',m,s.degree(num,u),s.degree(den,u),flush=True)
 fs=s.factor_list(num**3-den**3*H)[1]
 for a,e in fs:
  if s.degree(a,t)==2:print('D',m,s.factor(s.discriminant(a,t)),flush=True)
