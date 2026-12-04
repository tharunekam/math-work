import sympy as s
t,u,k,S,P=s.symbols('t u k S P')
p=(t-1)**3*(t-k)**2
def even(p):
    coeffs=s.Poly(p,t)
    return s.Poly(sum(coeffs.nth(2*j)*u**j for j in range((coeffs.degree()//2)+1)),u)
def inv(a,b):
    return s.factor(1-a**2/(4*b))
D=even(p);print('degree5 even denominator',D.as_expr(),'discriminant',s.factor(s.discriminant(D.as_expr(),u)))
for v in s.solve(s.discriminant(D.as_expr(),u),k):
    print('5',v,s.factor(D.as_expr().subs(k,v)))
    if v in [1,0]:continue
    q=s.solve(D.as_expr().subs(k,v),u)[0]
    print('quartic',s.factor((u-q)*(u-v**2)),'invariant',inv(-q-v**2,q*v**2))
p=(t-1)**3*(t**2-S*t+P)**2
D=even(p);c=[D.nth(i) for i in range(4)]
f=s.factor(3*c[3]*c[1]-c[2]**2)
g=s.factor(27*c[3]**2*c[0]-c[2]**3)
print('degree7 conditions',f,g)
print('resultant on S',s.factor(s.resultant(f,g,P)))
print('resultant on P',s.factor(s.resultant(f,g,S)))
for sv in [0,-2,-s.Rational(3,2),-s.Rational(16,125)]:
    for pv in [1,s.Rational(1,3),s.Rational(5,12),-s.Rational(1,125)]:
        sub={S:sv,P:pv}
        if f.subs(sub) or g.subs(sub):continue
        n=s.factor(p.subs(sub));den=s.factor(D.as_expr().subs(sub).subs(u,t**2))
        a=2*pv-sv**2;b=pv**2
        print('7',sv,pv,'numerator',n,'even denominator',den,'gcd',s.factor(s.gcd(n,den)),'invariant',inv(a,b))
