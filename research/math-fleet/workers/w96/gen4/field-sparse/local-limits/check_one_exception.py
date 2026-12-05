"""Sharp dyadic horizon with one exceptional mark on one unit-affine Ruzsa graph.

Run with Python 3 and SymPy. The certificate uses integer resultants and
polynomial Euclid over prime supports, without factoring large resultants.
"""

import argparse
import json
from functools import cache
from math import gcd, isqrt, lcm, prod
from sympy import Poly, Symbol, primerange

T = Symbol("T")
SMALL_PRIMES = prod(map(int, primerange(2, 257)))


@cache
def residual(d, j):
    """Primitive part of [d(T^j-1)-j(T^d-1)]/(T^g-1)^2, g=gcd(d,j)."""
    return Poly(d*(T**j-1)-j*(T**d-1), T).exquo(
        Poly((T**gcd(d,j)-1)**2, T)).primitive()[1]


@cache
def coefficients(d, j):
    return tuple(map(int, reversed(residual(d,j).all_coeffs())))


def trim(coeff):
    while coeff and coeff[-1] == 0:
        coeff.pop()
    return coeff


def without(n, factors):
    """Remove every prime of factors, with its entire multiplicity, from n."""
    while (common := gcd(n, factors)) > 1:
        n //= common
    return n


def gcd_parts(modulus, a, b):
    """For every prime of modulus return its exact monic polynomial gcd.

    Each output is a modulus and a polynomial. The moduli have disjoint
    prime supports whose union equals the input support. Pivot factors are
    separated before inversion. Only the prime support, not its powers, is
    needed. The inputs used here never vanish simultaneously at any prime.
    """
    if modulus == 1:
        return
    a, b = (trim([v % modulus for v in row]) for row in (a,b))
    while b:
        common = gcd(b[-1], modulus)
        if common > 1:
            yield from gcd_parts(common, a, b)
            yield from gcd_parts(without(modulus, common), a, b)
            return
        inv = pow(b[-1], -1, modulus)
        b = [v*inv % modulus for v in b]
        while len(a) >= len(b):
            quotient = a.pop()
            shift = len(a)+1-len(b)
            for i in range(len(b)-1):
                a[i+shift] = (a[i+shift]-quotient*b[i]) % modulus
            trim(a)
        a, b = b, a
    assert a and a[-1] == 1
    yield modulus, a


def times_variable(a, monic, modulus):
    coeff = [0]+a
    if len(coeff) == len(monic):
        top = coeff.pop()
        coeff = [(v-top*c) % modulus for v,c in zip(coeff, monic)]
    return trim(coeff)


def later_supports(d, e, modulus, common):
    """At each e<j≤256, which primes may have a common root at offset j?"""
    if len(common) == 2:
        base = -common[0] % modulus
        gd = pow(base,d,modulus)
        power = pow(base,e,modulus)
        for j in range(e+1,257):
            power = power*base % modulus
            yield gcd(modulus, d*(power-1)-j*(gd-1))
        return
    powers = [[1]]
    for _ in range(256):
        powers.append(times_variable(powers[-1], common, modulus))
    for j in range(e+1,257):
        coefficient = [0]*(len(common)-1)
        for i,v in enumerate(powers[j]):
            coefficient[i] += d*v
        for i,v in enumerate(powers[d]):
            coefficient[i] -= j*v
        coefficient[0] += j-d
        divisor = 1
        for part,g in gcd_parts(modulus, common, coefficient):
            if len(g)>1:
                divisor = lcm(divisor,part)
        yield divisor


def five_hits(modulus, divisors):
    """Primes of the result divide at least five distinct entries."""
    levels = [modulus,1,1,1,1,1]
    for divisor in divisors:
        for k in range(5,0,-1):
            levels[k] = lcm(levels[k],gcd(divisor,levels[k-1]))
    return levels[-1]


def upper_rows():
    rows=[]
    for d in range(1,9):
        common_degrees = {}
        survivors = set()
        checks=0
        for e in range(d+1,48):
            if residual(d,e).degree()==0:
                # Its nonzero primitive constant is 1.
                assert abs(coefficients(d,e)[0])==1
                continue
            for z in range(e+1,49):
                resultant=abs(int(residual(d,e).resultant(residual(d,z))))
                assert resultant>0
                checks+=1
                modulus=without(resultant, SMALL_PRIMES)
                for part,common in gcd_parts(modulus,coefficients(d,e),coefficients(d,z)):
                    degree=len(common)-1
                    common_degrees[degree]=common_degrees.get(degree,0)+1
                    if degree:
                        retained=five_hits(part,later_supports(d,e,part,common))
                        if retained>1:
                            survivors.add(retained)
        rows.append({"d":d,"resultants":checks,"gcd_degrees":common_degrees,"survivors":sorted(survivors)})
    assert [row["survivors"] for row in rows]==[[],[],[],[],[],[281],[],[]]
    return rows


def remaining_field():
    p=281
    assert all(p%i for i in range(2,17))
    lines=[]
    for g in range(2,p):
        # p>8, so each second regular offset fixes the slope.
        slopes={(pow(g,d,p)-1)*pow(d,-1,p)%p for d in range(1,9)}-{0}
        for s in sorted(slopes):
            hits=[j for j in range(257) if pow(g,j,p)==(1+s*j)%p]
            if sum(j<=8 for j in hits)>=2 and sum(j<=48 for j in hits)>=4 and len(hits)>=8:
                order=next(k for k in range(1,p) if pow(g,k,p)==1)
                lines.append({"G":g,"s":s,"order":order,"offsets":hits})
    assert lines==[{"G":248,"s":160,"order":140,"offsets":[0,6,44,47,135,150,152,195]}]
    return lines


def witness(p, g, s, anchor, exceptions, horizon):
    """Greedily select distinct lifts, then check the completed witness from scratch."""
    period=p*(p-1)
    v=1+(p-1)*((1-s)%p)
    rotation=(p-1)*(-pow(v,-1,p)%p)-anchor
    assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
    assert len({pow(g,i,p) for i in range(p-1)})==p-1
    assert gcd(v,period)==1
    inv=pow(s,-1,p)
    least=sorted(anchor+i+(p-1)*((i-(pow(g,i,p)-1)*inv)%p) for i in range(p-1))
    marks=list(exceptions)
    sums={a+b for i,a in enumerate(marks) for b in marks[i:]}
    used=set()
    for k in range(horizon+1):
        bound=(k+1)*4**k
        options=sorted((x+t*period,x) for x in least if x not in used for t in range(1+(bound-x)//period))
        for y,x in options:
            if len(marks)>=2**k+1:
                break
            if x in used or y in marks:
                continue
            new={a+y for a in marks}|{2*y}
            if len(new)!=len(marks)+1 or not sums.isdisjoint(new):
                continue
            sums.update(new)
            marks.append(y)
            used.add(x)
        assert len(marks)==2**k+1
    marks.sort()
    regular=[x for x in marks if x not in exceptions]
    assert all(v*(x+rotation)%p!=pow(g,v*(x+rotation),p) for x in exceptions)
    assert all(v*(x+rotation)%p==pow(g,v*(x+rotation),p) for x in regular)
    assert len({v*(x+rotation)%p for x in regular})==len(regular)
    sum_count=len(marks)*(len(marks)+1)//2
    assert len({a+b for i,a in enumerate(marks) for b in marks[i:]})==sum_count
    ranks=[marks[2**k] for k in range(horizon+1)]
    assert all(x<=(k+1)*4**k for k,x in enumerate(ranks))
    return {"p":p,"G":g,"s":s,"anchor":anchor,"inverse_multiplier":v,"rotation":rotation,
            "exceptions":exceptions,"marks":marks,"ranks":ranks,"unordered_sums":sum_count}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--witness-only",action="store_true")
    args=cli.parse_args()
    result={"witness":witness(137,67,16,1,[0],7),
            "two_exception_witness":witness(269,86,259,3,[0,1],8),"remaining_field":remaining_field()}
    if not args.witness_only:
        result.update(upper_sieve=upper_rows(),sharp_horizon=7)
    print(json.dumps(result,sort_keys=True,indent=2))
