import sympy as S
a,r,s=S.symbols('a r s')
D=1-a**3; Z=1+a**3; H=a**4-2*a; K=1-2*a**3
F=(Z*r*s)**3-3*Z*K**2*(r*s)**2+3*D*Z**2*K*r*s+H**3*(r**3+s**3)-D*K**3
lc=S.Poly(F,a).LC()
assert S.expand(lc-(r+s-2)*(r*r+s*s+4-r*s+2*r+2*s))==0
assert S.expand(lc.subs(r,1)-(s-1)*(s*s+s+7))==0
assert S.expand(F.subs({r:1,a:1})-(s-1)*(7*s*s+s+1))==0
assert S.expand(S.Poly(F,s).LC().subs(r,1)-(Z**3+H**3))==0
assert S.expand(Z+H-(a*a+a-1)**2-a*a*(1-a))==0
print('all five collision and pole identities verified')
