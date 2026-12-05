"""Check the local invariants and degrees used to control divisible sections on large fibers."""
from math import gcd
import json
from flint import fmpz_poly

t = fmpz_poly([0,1])
b = 12*t+7
c = 12*t**2+19*t+8
A = b*c
B = b+c+A
C = 1+b+c
assert c == b*(t+1)+1
assert b-1 == 12*(t+2)-18
diff = (c-b,A-b,A-c)
discriminant = 16*(diff[0]*diff[1]*diff[2])**2
c4 = 16*(diff[0]**2-diff[0]*diff[1]+diff[1]**2)
assert c4 == 16*(B**2-3*A*C)
assert (c4**3).gcd(discriminant).degree() == 0
assert (c4**3).degree() == 18 and discriminant.degree() == 16
rows = []
for u in range(16):
    if u%8 not in (4,7):
        continue
    d,e,f = [int(v(u)) for v in diff]
    if u%8 == 4:
        assert (d*e*f)%16 == 8
    else:
        assert (d*d-d*e+e*e)%8 == 4
    rows.append(dict(t_mod_16=u, difference_product_mod_16=d*e*f%16,
                     c4_over_16_mod_8=(d*d-d*e+e*e)%8))
# The integral generalized model has c4=b2^2-24*b4, b2=a1^2+4a2, b4=2a4+a1*a3.
for a1 in range(16):
    for a2 in range(4):
        for a3 in range(16):
            for a4 in range(8):
                invariant=(a1*a1+4*a2)**2-24*(2*a4+a1*a3)
                assert invariant%2 or invariant%16==0
for u in range(9):
    if u%3 == 2:
        assert int((A-c)(u))%3 == 0 and int((A-c)(u))%9 != 0
out=dict(j_numerator_degree=(c4**3).degree(),j_denominator_degree=discriminant.degree(),
         common_polynomial_degree=(c4**3).gcd(discriminant).degree(),
         invariants_mod_16=rows,integral_c4_checks=16*4*16*8)
print(json.dumps(out,indent=2))
