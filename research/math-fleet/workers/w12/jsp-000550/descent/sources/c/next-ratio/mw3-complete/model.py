"""Verify nodal thicknesses and the geometric component group over F4."""
import json
from math import gcd, lcm

h = 14
m = 1 << h

def add(z, w):
    return ((z[0]+w[0]) % m, (z[1]+w[1]) % m)

def mul(z, w):
    a, b = z
    c, d = w
    return ((a*c-b*d) % m, (a*d+b*c-b*d) % m)

def evaluate(coeffs, z):
    out = (0, 0)
    for c in reversed(coeffs):
        out = add(mul(out, z), (c, 0))
    return out

def critical(root):
    coeffs = [8,0,-75,0,40,9]
    for j in range(1,h):
        d = 1 << j
        options = []
        for i in range(2):
            for k in range(2):
                u = add(root, (i*d,k*d))
                if all(c % (2*d) == 0 for c in evaluate(coeffs,u)):
                    options.append(u)
        assert len(options) == 1
        root = options[0]
    dval = evaluate([81,48,0,-150,0,48,9],root)
    v = min((x&-x).bit_length()-1 for x in dval if x)
    assert 2 < v < h
    return (root,dval,v-2)

nodes = [critical(u) for u in [(1,0),(0,1),(1,1)]]
length = [n[2] for n in nodes]
a,b,c = length
g = gcd(*length)
order = a*b+a*c+b*c
invariants = [g,order//g]
assert length == [8,2,2] and invariants == [2,18]
print(json.dumps(dict(precision=h,nodes=nodes,geometric_component_invariants=invariants,
                      component_exponent=lcm(*invariants),torus_order=3),indent=2))
