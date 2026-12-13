from fractions import Fraction as F
import json, sys
h=F(143,1000); D0=240000; r_upper=F(1)
a0_upper=F(1733,2000)
x=F(1001,1000)**2
assert F(4,3)-x > 16*h*h*x
# sqrt(3)>17/10, pi>3 give c=pi*sqrt(3)/81 >17/270.
c_lower=F(17,270)
assert F(200,14)*c_lower>6*h
comparisons=[]
for lam, lower in [(F(1,14),F(1,6)),(F(1,10),F(1,10)),(F(1,9),F(1,14)),(F(3,25),F(1,19))]:
    charge=lam/h*(1+r_upper/D0)
    assert charge<1-3*lower
    comparisons.append(dict(Q_over_D=str(lam),m_over_n_strict_lower=str(lower),charge_upper=str(charge),margin=str(1-3*lower-charge)))
delta=F(3,40)
a=2*h*10*(1-F(3,12))
assert a==F(429,200)
assert F(1732,1000)**2<3<F(1733,1000)**2
A=F(99,40); r4=F(231,100)
assert a/a0_upper>A and 4/F(1732,1000)<r4
slope=A-2*delta-r4
intercept=2*delta*A+F(4,3)
assert slope==F(3,200) and slope*D0>intercept
print(json.dumps(dict(python=sys.version.split()[0],checks='PASS',cap_derivative_squared_margin=str(F(4,3)-x-16*h*h*x),joint_absorption_margin=str(F(200,14)*c_lower-6*h),comparisons=comparisons,shortening_delta=str(delta),shortening_polynomial_lower_at_D0=str(slope*D0-intercept)),indent=2))
