"""Exact symbolic checks for the split-cubic and transverse conic constructions."""
import json
import sympy as p

s,w,x,z,k,v,b=p.symbols('s w x z k v b')
R=v*s*s-2*s+1
B=v*s*s*(s+1)/(s-1)-2*s-1
C=1+v*B
Y=(1+R)*(1+(s+1)*R/(s-1))*(1+R/s)
assert p.cancel((1+R)*(1+B*R)*(1+C*R)-Y*Y)==0
poly=v*z**3+(v-2)*z*z+(1-b)*z+b+1
assert p.cancel(poly.subs({z:s,b:B}))==0
abscissa=x**3-(2*b+v-1)*x*x+(b*b-2*b*(v-1)-4*b-4)*x-b*b*(v-1)-4
assert p.expand(p.resultant(poly,x-v*z*z+2*z-1,z)-v*v*abscissa)==0
d=s-1;v0=d*w;t=v0-1;b0=s*s*(s+1)*w-2*s-1;c0=1+v0*b0
R0=s*s*v0-2*s+1;P=d*(s+3);D=(s*s-1)*(s*s+4*s-1);E=s*s+2*s-1
U=(s+1)*E*w-2*s-4
V=s*s*(s+1)**2*w*w-(s+1)*(s*s+4*s+1)*w+2*s+3
assert p.expand(U*U-4*V-(s+1)**2*(D*w*w-4*P*w+4))==0
assert p.expand(D-P*P-8*(s-1))==0
assert p.expand(E*E-D-4*s*s)==0
h=s*d+1;j=1-h*w
M0=1+b0*j
N0=(1+t)*(1+b0*t)-M0*t
cQ=-(2*h+d)*w+b0*(j*j-v0)-c0*(t+R0)
M=M0-2*c0;N=N0+2*cQ
A=b0*c0;A2=b0+c0+A
q=x*x-U*x+V
assert p.expand((1+x)*(1+b0*x)*(1+c0*x)-(M*x+N)**2-q*(A*x+A2-M*M+A*U))==0
res=p.resultant(poly.subs({v:v0,b:b0}),x-v0*z*z+2*z-1,z)
assert p.expand(res-(v0**2)*(x-R0)*q)==0
subs={s:k-1,w:k+2}
assert p.expand(b0.subs(subs)-(k**4-3*k*k+1))==0
assert p.expand(c0.subs(subs)-(k**6-7*k**4+13*k*k-3))==0
special_y=P*(s+3)+2
assert p.expand((D*w*w-4*P*w+4).subs(w,s+3)-special_y**2)==0
marks=[t,R0,(U+(s+1)*special_y)/2,(U-(s+1)*special_y)/2]
assert set(p.expand(q.subs(subs)) for q in marks)=={
 k*k-5,k*k-1,k**4+2*k**3-3*k*k-6*k-1,k**4-2*k**3-3*k*k+6*k-1}
print(json.dumps({'rational_cubic_root_witness':True,'conjugate_line_identity':True,
                  'abscissa_resultant':True,'Pell_discriminant':True,
                  'Andrasek_coefficients_and_four_abscissas':True}))
