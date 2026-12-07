import sympy as S
w,p,k,A=S.symbols("w p k A")
s=S.symbols("s")
c=w**4+6*w*w+12
f=A*((w+p)**2-k)
g=w**3+p*w*w+(3-k/2)*w+p*(3+k/2)
difference=S.Poly(S.expand((1+c*f)/A-g*g),w)
assert all(difference.nth(i)==0 for i in range(3,7))
assert S.factor(difference.nth(1))==p*(k*k+12)/2
for R,Y,disc in [
    (-3,-S.Rational(1,3),-k*k*(108*k*k-1)),
    (-2,-S.Rational(1,4),-(8*k-1)**3*(24*k+1)/64),
    (-4,-S.Rational(1,4),-(8*k+1)**3*(24*k-1)/64)]:
    line=Y+k*(s-R)
    cubic=1+(s*s+6*s+12)*line
    assert S.factor(S.discriminant(cubic,s)-disc)==0
f=(s-1)/12
F=(1+3*f)*(1+4*f)*(1+(s*s+6*s+12)*f)
assert S.factor(F-s*(s+3)**2*(s+2)**2/144)==0
print("Verified quadratic coefficient comparison, every tangent discriminant and the recurring section.")
