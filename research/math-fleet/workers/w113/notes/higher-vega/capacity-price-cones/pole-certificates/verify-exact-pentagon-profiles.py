"""Rational controls and endpoint identities in the sharp pentagon profiles."""
from fractions import Fraction as F
import json
B=F(1,700)
delta_max=F(1,10000)
b_min=F(1,50)-delta_max
assert F(40,3)*delta_max<B
assert F(1,10)-2*B>F(97,1000) and F(1,10)+2*B<F(103,1000)
assert F(1,10)-3*B>F(95,1000)
assert 100/F(97,1000)<1031
tv_fraction=F(95,1000)/(2*F(103,1000)**2)-F(5155,1400)
assert tv_fraction>F(3,4)
trade=F(3,4)*b_min-F(1,280)
assert trade>F(1,100)
assert F(5,2)*B==F(1,280)
assert F(1,2)*(F(201,1000)*2)*(F(1,2)-F(201,1000)*2)<b_min
assert (F(1,2)-F(203,1000))**2 < F(1,4)-4*F(201,1000)**2
assert (1-F(203,1000)-2*F(201,1000))/2>F(19,100)
# The minimum polynomial has degree two; three points determine all coefficients.
for a in [F(0),F(1),F(2)]:
    b=a*(F(1,2)-2*a);l=1-4*a
    assert l*(F(1,2)-l-a)-b==10*(a-F(1,5))*(F(1,4)-a)
    assert (F(1,2)-2*a)**2+4*b==F(1,4)-4*a*a
# Exact differentiation at zero: A'=10/3, U'=4 A A'/sqrt(1/4−4A²).
a,sa=F(1,5),F(3,10)
ad=1/(4*a-F(1,2))
assert ad==F(10,3) and 4*ad==F(40,3) and 4*a*ad/sa==F(80,9)
print(json.dumps({'delta_maximum':str(delta_max),'sum_maxima_T_factor_lower':str(tv_fraction),
 'joint_edit_T_factor_lower':str(trade),'asserted_T_factor':'1/100',
 'sharp_pointwise_missing_factor':10,'downward_derivative':'-40/3',
 'upward_derivative':'80/9'},indent=2))
