"""Rational bounds for the canonical quadratic height by homogeneous duplication."""
from fractions import Fraction as Q
from math import factorial
D=193062509277365;B=-432*D**2
M=59554861325079120
P=(121582267716,42203758351845636);T=(164250273756,66445969995525996)
def add(p,q):
    x,y=map(Q,p);u,v=map(Q,q)
    g=(y-v)/(x-u) if x!=u else 3*x*x/(2*y)
    z=g*g-x-u
    return z,g*(x-z)-y
def double_x(x):
    a,b=x.numerator,x.denominator
    return Q(a**4-8*B*a*b**3,4*(a**3*b+B*b**4))
K=factorial(8)*max(1,8*abs(B))**7;C=K.bit_length()
def interval(x,k=6):
    x=Q(x)
    for _ in range(k):x=double_x(x)
    bits=max(abs(x.numerator),x.denominator).bit_length()
    lo=(Q(bits-1)-Q(C,3))/4**k
    hi=(Q(bits)+Q(C,3))/4**k
    return lo,hi
u,v,w=[interval(x) for x in (P[0],T[0],add(P,T)[0])]
off=max(abs((w[0]-u[1]-v[1])/2),abs((w[1]-u[0]-v[0])/2))
eig=min(u[0],v[0])-off
print('uniform single doubling bit defect upper',C,'normalized q(P),q(Q),q(P+Q) intervals',u,v,w)
print('off diagonal abs upper',off,'quadratic eigenvalue lower',eig)
assert eig>1
hx=eig*(M-1)**2-Q(C,3)
h_root=(hx-(12*D*21174).bit_length()-1)/2
print('x naive bit-height floor',hx.numerator//hx.denominator)
print('max of second and third root naive bit-height floor',h_root.numerator//h_root.denominator)
delta=D*21174**3
h_den=(2*h_root-delta.bit_length())/3
print('common positive-column denominator bit-height floor',h_den.numerator//h_den.denominator)
