import sympy as S
from functools import reduce
x,a=S.symbols('x a')
for r in range(3):
    t=a*(x+1)+r
    f=S.Poly((1+x)*(1+x*t)*(1+x*(t-1)**2),x)
    coeff=[S.Integer(1)]
    for i in range(1,4):
        coeff.append(S.expand((f.nth(i)-sum(coeff[j]*coeff[i-j] for j in range(1,i)))/2))
    square=S.Poly(sum(c*x**i for i,c in enumerate(coeff))**2,x)
    differences=[S.Poly(square.nth(i)-f.nth(i),a,domain=S.QQ) for i in (4,5,6)]
    g=reduce(S.gcd,differences)
    print('r',r,'gcd',S.factor(g.as_expr()),'roots',S.roots(g.as_expr()),'factor',len(str(g.as_expr())))
    for val in S.roots(g.as_expr()):
        b= t.subs(a,val).expand();Y=sum(c*x**i for i,c in enumerate(coeff)).subs(a,val).factor()
        print(str(b),str(Y))
