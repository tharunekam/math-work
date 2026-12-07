"""Census of actual planar lines over F4(t), using normalized polynomial coefficients."""
from collections import Counter
from itertools import combinations, product
import json


# F4 = F2[z]/(z^2+z+1), with the coefficients stored in two bits.
MUL = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
INV = (0,1,3,2)


# Polynomials in t, again with two bits per F4 coefficient.
def scale(poly, factor):
    out = 0
    shift = 0
    while poly:
        out |= MUL[poly & 3][factor] << shift
        shift += 2
        poly >>= 2
    return out


def mul(a,b):
    out = 0
    while b:
        out ^= scale(a, b & 3)
        a <<= 2
        b >>= 2
    return out


def degree(a):
    return (a.bit_length()-1)//2


def lead(a):
    return a >> (2*degree(a))


def divmod_poly(a,b):
    assert b
    q = 0
    degree_b = degree(b)
    inv_lead = INV[lead(b)]
    while a and degree(a) >= degree_b:
        shift = 2*(degree(a)-degree_b)
        coeff = MUL[lead(a)][inv_lead]
        q ^= coeff << shift
        a ^= scale(b, coeff) << shift
    return q,a


def gcd(a,b):
    while b:
        _,r = divmod_poly(a,b)
        a,b = b,r
    return scale(a, INV[lead(a)]) if a else 0


def line_key(p,q):
    a,b = p[1]^q[1],p[0]^q[0]
    c = mul(a,p[0]) ^ mul(b,p[1])
    denominator = gcd(gcd(a,b),c)
    coefs = [divmod_poly(x,denominator) for x in (a,b,c)]
    assert all(r==0 for _,r in coefs)
    coefs = [q for q,_ in coefs]
    unit = INV[lead(next(x for x in coefs if x))]
    return tuple(scale(x,unit) for x in coefs)


def embedded_point(x):
    D = len(x)
    return (sum(a << (2*i) for i,a in enumerate(x)),
            sum(a << (2*D*i) for i,a in enumerate(x)))


def census(d):
    m = 4**d
    points = [embedded_point(x+(a,)) for x in product(range(4),repeat=d) for a in (0,1)]
    assert len(set(points)) == 2*m
    lines = Counter(line_key(p,q) for p,q in combinations(points,2))
    counts = Counter(lines.values())
    assert set(counts)=={1,6}
    assert counts[1]==m*m and 6*counts[6]==m*(m-1)
    assert 2*counts[1]+12*counts[6] == 2*m*(2*m-1)
    assert counts[1]>=3+counts[6] and 32*counts[6]>=(2*m)**2
    return dict(d=d,n=2*m,t2=counts[1],t3=0,t4=counts[6],enumerated_pairs=m*(2*m-1))


if __name__=="__main__":
    print(json.dumps([census(d) for d in [1,2,3]], indent=2))
