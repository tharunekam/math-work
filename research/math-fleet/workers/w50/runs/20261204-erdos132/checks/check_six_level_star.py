"""Verify the six star levels exactly and optionally repeat the finite discovery search."""
import argparse
import json
from math import gcd, isqrt

def values(roots):
    rows = []
    for j, q in enumerate(roots):
        t = 4**j
        left = 9*q*q + 2967488 + 1847*t*t
        right = 3017296*t
        assert left == right
        rows.append(dict(q=q, t=t, left=left, right=right))
    d = 2967488*1847
    s = isqrt(d)
    assert s*s < d < (s+1)**2
    return dict(curve="9*q^2+2967488+1847*t^2=3017296*t",
                sqrtRadicand=d, squareBracket=[s*s,(s+1)**2], rows=rows)

def search():
    t = 4**5
    a, b, c = (t-4)*(t-16)//45, -(t-1)*(t-16)//36, (t-1)*(t-4)//180
    for y in range(1, 1005):
        v = y*y
        for x in range(y//2+5):
            u = x*x
            lower = max(0, (-(a*u+b*v))//c)
            upper = 5*v-4*u-1
            if upper < lower:
                continue
            for z in range(isqrt(lower)+1, isqrt(upper)+1):
                w = z*z
                roots = [x,y,z]
                u0,u1,u2 = u,v,w
                for _ in range(3):
                    a3 = 21*u2-84*u1+64*u0
                    if a3 <= 0 or isqrt(a3)**2 != a3:
                        break
                    roots.append(isqrt(a3))
                    u0,u1,u2 = u1,u2,a3
                if len(roots) != 6 or gcd(x,gcd(y,z)) != 1:
                    continue
                beta = 5*v-4*u-w
                alpha = 60*v-240*u+4*beta
                if alpha>0 and beta>0 and isqrt(alpha*beta)**2 != alpha*beta:
                    return roots
    raise ValueError("No six-level witness found within the indicated bounds")

parser = argparse.ArgumentParser()
parser.add_argument("--search", action="store_true")
args = parser.parse_args()
witness = [73,1004,2232,4504,8488,11304]
if args.search:
    assert search() == witness
print(json.dumps(values(witness), indent=2))
