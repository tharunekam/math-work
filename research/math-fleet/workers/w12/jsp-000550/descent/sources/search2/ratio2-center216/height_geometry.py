"""Algebraic endpoint controls, with rational bounds for the whole real path."""
from fractions import Fraction as F
from sympy import symbols, expand, rem, QQ
import json

x,y,t,z,s,a,h=symbols('x y t z s a h')
def f(q):return q*(q*q-1)*(q*q-4)
def D(q):return 9*q**6+32*q**5-100*q**3+32*q+36

# Saturate by x because the hypothesis has x>=3.
formal=2*(y**5-2*x**5)-5*(y**3-2*x**3)
z_scaled=5*(y**3-2*x**3)-8*(y-2*x)
assert expand(formal-z_scaled)==expand(2*(f(y)-2*f(x)))
assert rem(D(a)-25*(a**3-2)**2,a**5-2,a,domain=QQ)==0
assert expand(f(8*h)-2*f(7*h))==expand(-6*h*(h*h-1)*(141*h*h-4))
assert expand(f(2*x)-2*f(x))==expand(30*x**3*(x*x-1))
# Polar numerator F_0(t,s) and ordinate with v/s^3 tending to -3.
coeff=[36,32,0,-100,0,32,9]
u=t*s
p=2*coeff[0]+coeff[1]*(t+s)+2*coeff[2]*u+coeff[3]*(t+s)*u+2*coeff[4]*u**2+coeff[5]*(t+s)*u**2+2*coeff[6]*u**3
fourth=expand(p+6*z*s**3).coeff(s,3);assert fourth==32*t**2+18*t**3+6*z
assert expand(x**3*fourth.subs({t:y/x,z:z_scaled/x**3}))==expand(32*x*y*y+48*y**3-60*x**3-48*y+96*x)
assert 32*4+48*8+60+F(48*2+96,9)<600
assert 8<F(8,5)**5 and F(6,5)**5>2 and F(23,20)**5>2 # a<1.15
assert F(23,20)+F(7,10000)<F(6,5)
sup_der=54*F(6,5)**5+160*F(6,5)**4+300*F(6,5)**2+32
assert sup_der<1000 and 4-sup_der*F(7,10000)>1
assert F(5*12*7+8,10000)<1
assert 5*7>30+F(4,9)
print(json.dumps(dict(kummer_coordinate='32xy^2+48y^3-60x^3-48y+96x',height_constant_inside_log=600,arch_x_threshold=100,real_log_first_coordinate_numerator=7,abelian_group_dimension=14,defining_number_field_degree=5),indent=2))
