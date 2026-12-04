import sympy as S
from sympy import factor as f, symbols, Rational as Q

def base(k,h,sign):
 v=k**6-1
 a,c,b,d=map(f,(k*(3*h*h-6*h+v),k*(3*h*h+6*h+v),3*h*h-6*k**3*h-v,3*h*h+6*k**3*h-v))
 if sign:a,b=-b,-a
 return a,b,c,d

def move(a,b,c,d,j):
 if j<4:
  u,w=(a,b) if j<2 else (c,d)
  return f(w*(2*u**3-w**3)/(u**3+w**3) if j%2==0 else -u*(2*w**3-u**3)/(u**3+w**3))
 x,y=(c,d) if j<6 else (-d,-c);s=f((y-b)/(x-a));t=f(b-s*a);r=f(-3*s*s*t/(s**3-1)-a-x);return r if j%2==0 else f(-s*r-t)

if __name__=='__main__':
 k,h=symbols('k h');
 for fixk,h0 in [(Q(1,2),h),(k,(k+1)*(k*k-k+1))]:
  for sign in [1] if fixk!=k else [0,1]:
   a,b,c,d=base(fixk,h0,sign);print('base',a,b,c,d)
   for j,l in [(6,6),(6,7),(7,6),(7,7)] if fixk!=k else [(4,4),(6,4),(6,6)]:
    e=move(a,c,b,d,j);g=move(a,b,c,d,l);N=f(e**3+g**3-a**3);print('move',j,l,'e',e,'g',g,'N',N)
