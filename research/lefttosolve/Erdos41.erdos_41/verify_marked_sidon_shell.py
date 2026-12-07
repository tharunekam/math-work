import json
from fractions import Fraction as F
from math import log
from collections import defaultdict

def mixed_parameters(d,u):
    K=J=4096*d**4*u**2
    S=2**44*d**12*u**7
    rho=F(1,2*u*J)
    assert rho*S/(1024*d**4*u)==2**21*d**4*u**3>=2*K+2
    assert F(1,J)+F(32*d**4,256**2*d**8*u**2)<F(1,1024*d**4*u**2)
    assert 2*d**4*F(1,512*d**4*u**2)==F(1,(16*u)**2)
    assert F(64*256*d**4*u*K,1)/(rho*S)==F(1,32*u)
    assert K==(64*d*d*u)**2
    return S
for d in [1,2,3,7,32,2**50]:
    for u in list(range(2,102))+[2**80]:mixed_parameters(d,u)

# Quartic ordered moments for a circular random variable are k! when each
# squared-radius moment through rank k agrees with the exponential law.
for b in [4,5,7,23,100,2**24]:
    a=F(2*b-6,b-2)
    pb=(2-a)/(b*(b-a))
    pa=(b-2)/(a*(b-a))
    p0=1-pb-pa
    assert p0>=0 and pa>0 and pb>0
    assert [p0*int(k==0)+pa*a**k+pb*b**k for k in range(4)]==[1,1,2,6]

def shell_terms(r):
    r=F(r);a=(r-1)**3/(r**3-1)
    constant=a*(1-r**-3)/3+(r**3/3-3*r**2+15*r-15/r+3/r**2-1/(3*r**3))/(r-1)**3
    log_coefficient=20/(r-1)**3
    return constant,log_coefficient
c,d=shell_terms(8)
# log(8) = 3 log(2) < 21/10 follows from exp(7/10)>2 using four Taylor terms.
assert 1+F(7,10)+F(7,10)**2/2+F(7,10)**3/6>2
lower=c/F(21,10)-d
assert lower>F(9,50)
deficit=2*lower-F(24,1024)
assert deficit>F(1,3)
print(json.dumps({'marked_parameter_cases':606,'radial_moment_cases':6,
 'exact_c8_lower':str(lower),'bounded_lambda_1024_deficit_lower':str(deficit),
 'numeric_c8':float(c)/log(8)-float(d)},indent=2))

