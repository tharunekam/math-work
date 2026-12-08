"""Find all positive off-circle rational roots of each exact trace equation."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import json
import sys
from sympy import cyclotomic_poly, symbols


def traces(order):
    z = symbols("z")
    descending = list(map(int,cyclotomic_poly(order,z,polys=True).all_coeffs()))
    polynomial = descending[:0:-1]
    degree = len(polynomial)
    power = [1] + [0]*(degree-1)
    powers = []
    for _ in range(order):
        powers.append(power)
        top = power[-1]
        power = [-top*polynomial[0]] + [power[i-1]-top*polynomial[i] for i in range(1,degree)]
    assert power == powers[0]
    return [tuple(a+b for a,b in zip(powers[j],powers[-j])) for j in range(order//2+1)]


def rational_roots(left,right,pivot):
    if pivot is not None:
        if left[pivot]*right[pivot] <= 0:
            return ()
        value=Fraction(right[pivot],left[pivot])
        if value==1:
            return ()
        n,d=value.numerator,value.denominator
        if n*n-n*d*left[0]+d*d*(right[0]-1):
            return ()
        if any(n*a!=d*b for a,b in zip(left[1:],right[1:])):
            return ()
        return (value,)
    if any(right[1:]):
        return ()
    disc=left[0]**2-4*(right[0]-1)
    if disc<0 or isqrt(disc)**2!=disc:
        return ()
    return {v for sign in [-1,1] if (v:=Fraction(left[0]+sign*isqrt(disc),2))>0 and v!=1}


def run(limit):
    checked=0
    found=Counter()
    expected={(2,1,6,1),(2,6,3,3),(3,1,2,4)}
    for h in range(1,limit+1):
        table=traces(h)
        for j,left in enumerate(table):
            pivot=next((i for i in range(1,len(left)) if left[i]),None)
            for k in range(1,len(table)):
                right=table[k]
                checked+=1
                for val in rational_roots(left,right,pivot):
                    assert val.denominator==1 and not any(right[1:])
                    key=(int(val),h//gcd(h,j),h//gcd(h,k),2-right[0])
                    assert key in expected,(h,j,k,key)
                    found[key]+=1
    assert set(found)==expected
    return {"orders_inclusive":[1,limit],"trace_pairs":checked,
            "field":"Q[X]/Phi_h(X), independent rational roots from coefficient comparisons",
            "matches":[{"radius":k[0],"spoke_angle_order":k[1],"chord_angle_order":k[2],
                        "squared_length":k[3],"instances":v} for k,v in sorted(found.items())]}


if __name__=="__main__":
    print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 180),indent=2))
