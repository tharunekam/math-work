import sympy as S
from sympy import factor as f
u,z=S.symbols('u z');pol=-(17*u**3+129*u**2+69*u+1)*z**3-3*(1-u)**3*z*z+3*(u*u+10*u+7)*(1-u)*z-(1-u)**3
lc=S.Poly(pol,u).LC();cc=S.Poly(pol,u).all_coeffs()[1]
def chord(P,Q):
 x,y=P;a,b=Q
 m=f(S.diff(pol,u).subs(u,x)/(3*y*y)) if P==Q else f((b-y)/(a-x));s=f(y-m*x);xx=f((cc-3*m*m*s)/(m**3-lc)-x-a);return xx,f(m*xx+s)
P=(S.Integer(1),-6*z);Q=(-S.Rational(1,2),3*(z-1)/2);T=chord(P,Q);A=chord(P,P);B=chord(Q,Q)
for label,p in [('A',A),('B',B),('T',T),('T2',chord(T,T)),('AQ',chord(A,Q)),('BP',chord(B,P))]:
 x=p[0];Y2=f((x*(3*z*z+1)-1)/3);print(label,'u',x,'Y²',Y2,flush=True)
