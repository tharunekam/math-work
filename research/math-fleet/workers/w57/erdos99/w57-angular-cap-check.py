from fractions import Fraction as F
import json, sys

checks = {
    'sqrt3_lower': F(1732,1000)**2 < 3,
    'sqrt3_upper': F(1733,1000)**2 > 3,
    'derivative_lower': 2-F(3,2)*(1+F(1,1200))**2 >= F(497,1000),
    's0_upper_using_pi_22_7': 1-3*F(1732,1000)/(2*F(22,7)) < F(174,1000),
    'cap_charge': F(323,1000)*F(1732,1000)/3 > F(186,1000),
    'epsilon_cutoff': F(65,78000) <= F(1,1200),
    'absorption': F(65,14)*F(186,1000) > 6*F(143,1000),
    'ratio_D14': F(1000,2002)*(1+F(1,78000)) < F(1,2),
    'ratio_D10': F(100,143)*(1+F(1,78000)) < F(7,10),
    'ratio_D9': F(1000,1287)*(1+F(1,78000)) < F(11,14),
    'ratio_3D25': F(120,143)*(1+F(1,78000)) < F(16,19),
    'shortening_a0': F(429,200)/(F(1733,1000)/2) > F(99,40),
    'shortening_4r': 4/F(1732,1000) < F(231,100),
    'shortening_polynomial': F(3,200)*78000-F(297,800)-F(4,3) > 0,
}
assert all(checks.values()), checks
print(json.dumps({'python':sys.version.split()[0], 'checks': checks, 'passed':sum(checks.values()),'scope':'Rational constants only; assumes classical pi<22/7 and does not verify geometric proof.'}, indent=2))
