import sympy as S
K,U=S.symbols('k u',nonzero=True)
h=(1+K)/(1-K)
b=S.factor(1+h*(U+1)); t=S.factor(K*K*U-(1-K)**2); c=S.factor(b*(t+1)+1); A=S.factor(b+c+b*c); D=S.factor(b*c); B=S.factor(1+b+c)
P=(0,1);Q=(U,S.factor((U+1)*(h*U+1)*(K*U+1))); T=(-1/c,0)
def plus(P,Q):
 x,y=P;u,v=Q
 if x==u: m=S.factor((3*D*x*x+2*A*x+B)/(2*y))
 else:m=S.factor((y-v)/(x-u))
 z=S.factor((m*m-A)/D-x-u)
 return z,S.factor(m*(x-z)-y)
def neg(P):return(P[0],-P[1])
if __name__=='__main__':
 for name,p in [('P+Q',plus(P,Q)),('P-Q',plus(P,neg(Q))),('P+Q+T',plus(plus(P,Q),T)),('P-Q+T',plus(plus(P,neg(Q)),T)),('P+2Q+T',plus(plus(plus(P,Q),Q),T))]:
  print(name,'x',p[0]);print(name,'y',p[1]);print(name,'spec',S.factor(p[0].subs(K,S.Rational(1,2))))
