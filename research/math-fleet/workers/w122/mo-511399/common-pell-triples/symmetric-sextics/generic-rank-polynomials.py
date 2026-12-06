"""Check the factorization in Z[t] and irreducibility over F_3 by Rabin's test."""
from functools import reduce
from math import gcd

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a

def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))])

def mul(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def mod3(a):
    return trim([x % 3 for x in a])

def rem3(a, b):
    a = mod3(a)
    b = mod3(b)
    while len(a) >= len(b):
        k = -a[-1] * pow(b[-1], -1, 3) % 3
        a = mod3(add(a, [0]*(len(a)-len(b)) + mul([k], b)))
    return a

def gcd3(a,b):
    while b:
        a,b = b,rem3(a,b)
    return mod3(mul([pow(a[-1], -1, 3)], a))

def irreducible16(f):
    h = mod3(f)
    assert len(h) == 17
    x = z = [0,1]
    for i in range(1,17):
        z = rem3(mul(mul(z,z),z),h)
        if i == 8:
            assert gcd3(mod3(add(z,[0,-1])),h) == [1]
    assert z == x

N = [1,0,-6,0,1]
D = [1,0,2,0,1]
N4 = mul([4],mul(N,N))
D2 = mul(D,D)
B = add(N4,D2)
A = mul(B,B)
S = reduce(mul, [[16],N,add(N4,mul([-1],D2)),[0,1],[1,0,-1]])
e = add(A,mul([-2],S))
f = add(A,mul([2],S))
H = [[0,1],[-1,1],[1,1],[-3,0,1],[-1,0,3],[1,-4,1],[-1,-2,1],[-1,2,1],[1,4,1]]
assert add(f,mul([-1],e)) == reduce(mul,[[-64]]+H)
assert e != f and len({tuple(h) for h in H}) == 9
for F in [e,f]+H:
    assert reduce(gcd,F,0) == 1
for a,b,c in H[3:]:
    assert b*b-4*a*c in [8,12]
for F in [e,f]:
    irreducible16(F)
print("Verified two primitive irreducible degree-16 polynomials and all nine factors of the third gap.")
