import sympy as s
u,t,z=s.symbols('u t z')
phi=u*u-u-1
assert s.expand(phi.subs(u,(s.sqrt(5)*t+1)/2)-s.Rational(5,4)*(t*t-1))==0
a=(z+1/z)/2
b=(z-1/z)/2
assert s.simplify(a*a-b*b)==1
X=u*u/4-1
A=1+X
B=1+(u+1)*X
C=1+u*u*X
assert s.expand(4*A-u*u)==0
assert s.expand(4*C-(u*u-2)**2)==0
assert s.expand(4*B-u*(u*u+u-4))==0
assert s.Poly(4*B,u).sqf_part().degree()==3
v0,v1=1,-1
for n in range(1,31):
    assert s.simplify(5**s.Rational(n,2)*s.chebyshevt(n,-1/s.sqrt(5))-v1)==0
    v0,v1=v1,-2*v1-5*v0
cycle=[4]
while (-2*cycle[-1])%5!=cycle[0]:
    cycle.append((-2*cycle[-1])%5)
assert cycle==[4,2,1,3]
assert all(cycle)
print("Normalized Pell identity, sole quadratic, and nonzero mod-5 cycle verified.")
