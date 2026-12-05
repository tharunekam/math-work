"""Check the physical rank-two coefficient identity symbolically for all dimensions."""
import sympy as sp

m, n, u, s = sp.symbols("m n u s")
a, b = n - 1, m - 1
c = a*b
residual = 1 - s/(s+c)*(1-a*b/((s+c+a)*(s+c+b)))
assert sp.factor(residual - c*(s+m*n)/((s+c+a)*(s+c+b))) == 0
physical = (m*n/(m*n+2*s)*residual).subs(s,-m*n*u/2)
A = m/(2*(m-1))
B = n/(2*(n-1))
factored = (1-u/2)/((1-u)*(1-A*u)*(1-B*u))
assert sp.factor(physical - factored) == 0

square = factored.subs({m:2,n:2})
print("normalized square transform:",sp.factor(square))
coefs = sp.series(sp.log(square),u,0,4).removeO()
first, second, third = [coefs.coeff(u,i) for i in range(1,4)]
assert first*third-second**2 == sp.Rational(97,192)
print("square log coefficients:", first, second, third)
p3 = [sp.Rational(49,36),sp.Rational(73,288),sp.Rational(8185,139968)]
assert p3[0]*p3[2]-p3[1]**2 == sp.Rational(309313,20155392)
checked = 0
for rows in range(2,12):
    for cols in range(2,10):
        a=sp.Rational(rows,2*(rows-1)); b=sp.Rational(cols,2*(cols-1))
        cs=[(1+a**p+b**p-sp.Rational(1,2)**p)/p for p in range(1,16)]
        for x,y,z in zip(cs,cs[1:],cs[2:]):
            assert x*z>y**2
            checked+=1
print(checked,"exact strict log-convexity inequalities; symbolic transform identities passed")
