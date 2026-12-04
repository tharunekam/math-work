"""Independent identities and good reduction checks for the checkpoint-five proofs."""
import sympy as s

v,w=s.symbols('v w')
den=v*(2-v**3)
r=(2*v**3-1)/den
y=(1+v**3)/den
z=v*y
assert s.cancel(r**3+y**3-z**3-1)==0
assert s.cancel((y-r)*v-1)==0
assert s.expand((2-v**3)*w**3-3*w*w+3*w-1-v**3-((2-v**3)*w-1-v**3)*(w*w-w+1))==0
assert s.cancel(s.diff(r,v)*den**2-2*(v**3+1)**2)==0
assert s.cancel(s.diff(y,v)*den**2-(v**6+8*v**3-2))==0
print('Half-index factorization and both derivatives verified.')

a,x,h=s.symbols('a x h')
js=[]
for sign in (-2,2):
    # Explicit cubic after setting X=(a+r)/(Z-r).
    A=a+sign
    Z=sign+A/x
    quartic=(Z-sign)*(Z**3-3*Z+a)
    assert s.cancel(A**2*quartic/(Z-sign)**4-(x**3+9*x**2+3*sign*A*x+A**2))==0
    a2,a4,a6=9,3*sign*A,A**2
    b2,b4,b6,b8=4*a2,2*a4,4*a6,4*a2*a6-a4**2
    disc=-b2**2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    js.append(s.factor((b2**2-24*b4)**3/disc))
q=h**2
target=-6912**2*q*(4*q-1)**3*(q-4)**3/(q-1)**8
assert s.cancel(s.prod(js).subs(a,-(h+1/h))-target)==0
print('Independent Weierstrass j functions',js)
def points(p,C):
    return 1+sum((y*y-x**3-C)%p==0 for x in range(p) for y in range(p))
print('counts and traces at 7 for B=16,256,-16',[(points(7,C),8-points(7,C)) for C in (16,256,-16)])
assert [points(7,C) for C in (16,256,-16)]==[9,3,7]

l=s.symbols('l')
di=s.cancel(6912**2*(25-4*a*a)**3/(4-a*a)**4)
di=s.factor(di.subs(a*a,4*(1+l)**2/(1-l)**2))
assert s.cancel(di-729*(l-1)**2*(9*l-1)**3*(l-9)**3/l**4)==0
assert s.cancel(di-di.subs(l,1/l))==0
b=-(x-1)*(x-3)/(8*x)
f=x*(x*x-1)*(x*x-9)
assert s.cancel(b*(1-b)+f/(4*x)**3)==0
fib=[sum((y**3-2*i*(i*i-1)*(i*i-9))%7==0 for y in range(7)) for i in range(7)]
assert sum(fib)+1==6 and points(7,4)==3
print('Noncommuting CM product',di)
print('Hexagon normalized class b(1-b)=-f/(4s)^3; twisted curve affine fiber counts',fib)


