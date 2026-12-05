"""Check the original curve equation over Q and emit homogeneous eclib coordinates."""
import json
import math
from fractions import Fraction
from pathlib import Path

cert = json.loads(Path(__file__).with_name("rank-five-certificate.json").read_text())
t = cert["parameter"]
assert t == 9932 and len(cert["points"]) == 5
b, c = 12*t+7, 12*t*t+19*t+8
A = b*c
roots = (A,b,c)
a2 = sum(roots)
a4 = A*b + b*c + c*A
a6 = A*b*c
print(a2,a4,a6)
for row in cert["points"]:
    x,y = map(Fraction,row)
    assert y*y == (x+A)*(x+b)*(x+c)
    z = math.lcm(x.denominator,y.denominator)
    X,Y = int(x*z),int(y*z)
    assert math.gcd(math.gcd(X,Y),z)==1
    print(X,Y,z)
