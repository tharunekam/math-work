"""Decide whether a fixed polynomial with terminating-decimal coefficients has infinitely many triangular preimages."""
from fractions import Fraction
from math import isqrt, lcm
import argparse
import json


def ten_power(exponent):
    return Fraction(10)**exponent


def decimal_exponent(number):
    """Return b if a positive rational equals 10**b."""
    if number <= 0:
        return None
    exponent = 0
    numerator, denominator = number.as_integer_ratio()
    while numerator % 10 == 0:
        numerator //= 10
        exponent += 1
    while denominator % 10 == 0:
        denominator //= 10
        exponent -= 1
    return exponent if numerator == denominator == 1 else None


def decimal_order(number):
    """Return floor(log_10(number)) exactly for any positive rational."""
    estimate = len(str(number.numerator)) - len(str(number.denominator))
    return estimate if number >= ten_power(estimate) else estimate-1


def roots_for_branch(B, terminal, degree, leading_order):
    constant = B[0]
    if constant <= 0:
        return
    num, den = constant.as_integer_ratio()
    p0 = Fraction(isqrt(num), isqrt(den))
    if p0**2 != constant:
        return
    p = [p0]
    for h in range(1,degree+1):
        middle = sum(p[i]*p[h-i] for i in range(1,h))
        p.append((B[h]-middle)/(2*p0))
        if 2*h < degree or p[h] == 0:
            continue
        if any(sum(p[i]*p[n-i] for i in range(n-h,h+1)) != (B[n] if n<=degree else 0)
               for n in range(h+1,2*h)):
            continue
        target = (p[h]**2 - (B[2*h] if 2*h<=degree else 0))/(8*terminal)
        b = decimal_exponent(target)
        if b is None or (2*h == degree and b < leading_order+2):
            continue
        yield {"length_slope":2*h, "length_offset":b, "leading_digit":terminal,
               "root_low_to_high":[str(c) for c in p]}


def decide(coefficients):
    q = [Fraction(int_value) for int_value in coefficients]
    while q and not q[-1]:
        q.pop()
    if len(q)<2 or q[-1] <= 0:
        raise ValueError("expected a nonconstant polynomial with positive leading coefficient")
    common = lcm(*(c.denominator for c in q))
    width = 0
    while common != 1:
        if common % 10 == 0:
            common //= 10
        elif common % 5 == 0:
            common //= 5
        elif common % 2 == 0:
            common //= 2
        else:
            raise ValueError("coefficient is not a terminating decimal")
        width += 1
    if q[0].denominator != 1:
        return {"infinite":False, "reason":"eventually nonintegral output","families":[]}
    if any(c<0 for c in q):
        return {"infinite":False,"reason":"first borrowed chunk","families":[]}
    degree = len(q)-1
    events = []
    for e,value in enumerate(q):
        packet = int(value*10**width)
        for j,character in enumerate(str(packet)[::-1]):
            jump = int(character)
            if jump:
                events.append((e,jump,80*ten_power(j-width)))

    B = [Fraction(0) for _ in q]
    sign_paths = []
    order = decimal_order(q[-1])

    def walk(index,current):
        if index == len(events):
            if current:
                sign_paths.extend(roots_for_branch(B,current,degree,order))
            return
        e,jump,weight = events[index]
        for following in (current-jump,current+jump):
            if 0<=following<=9:
                addition = (current-following)*weight
                B[e] += addition
                walk(index+1,following)
                B[e] -= addition
    for units in range(10):
        B[0] = Fraction(9-8*units)
        walk(0,units)
    return {"infinite":bool(sign_paths),"reason":"exhaustive compatible root identities",
            "families":sign_paths}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients",nargs="+",help="coefficients from constant to leading, e.g. 0 1/10")
    args = parser.parse_args()
    print(json.dumps(decide(args.coefficients),indent=2))
