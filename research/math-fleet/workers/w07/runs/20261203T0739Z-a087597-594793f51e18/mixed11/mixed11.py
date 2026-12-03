"""Stable decimal blocks and a period-22 square obstruction for n=P(10^K)/33."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
import json
from pathlib import Path
import sys


PERIOD = 22
BLOCK = 10**PERIOD
MODULUS = 1089
PRIME = 21649


def evaluate(coefficients, x):
    result = 0
    for coefficient in reversed(coefficients):
        result = result*x + coefficient
    return result


def digits_difference(n):
    word = str(n)
    return int("".join(str(abs(ord(a)-ord(b))) for a,b in zip(word,word[1:])) or "0")


def numerator(p):
    coefficients = [0]*(2*len(p)-1)
    for i,a in enumerate(p):
        coefficients[i] += 33*a
        for j,b in enumerate(p):
            coefficients[i+j] += a*b
    return coefficients


def finite_certificate():
    assert all(PRIME % d for d in range(2,isqrt(PRIME)+1))
    assert (BLOCK-1) % PRIME == 0 and (BLOCK-1) % (PRIME**2) != 0
    assert (BLOCK-1) % MODULUS == 0
    denominators = Counter()
    for initial in range(MODULUS):
        if initial % 11 == 0:
            continue
        word = []
        remainder = initial
        for _ in range(PERIOD):
            digit, remainder = divmod(10 * remainder, MODULUS)
            word.append(digit)
        assert remainder == initial
        differences = [abs(word[i-1]-word[i]) for i in range(PERIOD)]
        value = int("".join(map(str,differences)))
        assert value % PRIME != 0
        denominators[(BLOCK-1)//gcd(value,BLOCK-1)] += 1
    return dict(denominators)


def construct(p):
    """Return the exact eventual Q, cutoff and period words, on K divisible by 22."""
    if len(p)<2 or p[-1]<=0 or sum(p)%33:
        raise ValueError("A positive leading coefficient and 33 | P(1) are required")
    f = numerator(p)
    # A whole number of periods separates every changed suffix from the plateau.
    bound = len(str(2178 + sum(map(abs,f))))+3
    margin = PERIOD*((bound+PERIOD-1)//PERIOD)
    width = 2*margin+2*PERIOD
    w = 10**width
    n = evaluate(p,w)//33
    m = n*(n+1)//2
    assert m > 0
    digits = [int(x) for x in reversed(str(m))]
    edges = [abs(a-b) for a,b in zip(digits,digits[1:])]
    def edge(pos):
        # Truncate the top of the actual input, with no edge to a leading zero.
        return edges[pos] if pos<len(edges) else 0
    q = [Fraction(0)]*(len(f)+1)
    words = []
    for i in range(len(f)):
        start = i*width
        for j in range(margin):
            q[i] += edge(start+j)*10**j
            q[i+1] += Fraction(edge(start+width-margin+j),10**(margin-j))
        period = [edge(start+margin+j) for j in range(PERIOD)]
        for j in range(width-2*margin):
            assert edge(start+margin+j) == period[j%PERIOD]
        word = sum(digit*10**j for j,digit in enumerate(period))
        words.append(word)
        v = Fraction(word,BLOCK-1)
        q[i] -= 10**margin*v
        q[i+1] += v/10**margin
    assert evaluate(q,w) == digits_difference(m)
    while q and q[-1]==0:
        q.pop()
    return width,q,words


def valuation(x,prime):
    def exponent(n):
        ans = 0
        while n%prime == 0:
            n //= prime
            ans += 1
        return ans
    if x == 0:
        raise ValueError("valuation at zero")
    return exponent(x.numerator)-exponent(x.denominator)


def family(a,b,e,shift):
    return [11*e,-3*b*10**shift,0,3*b*10**(3*shift),0,11*a*10**(5*shift)]


def example(a,b,e,shift):
    p = family(a,b,e,shift)
    width,q,words = construct(p)
    f = [8*x for x in q]
    f[0] += 1
    minimum = min(valuation(c,PRIME) for c in f if c)
    assert minimum == -1
    assert words[5]%PRIME != 0
    for k in (width+PERIOD,width+2*PERIOD):
        w = 10**k
        n = evaluate(p,w)//33
        assert evaluate(q,w) == digits_difference(n*(n+1)//2)
    return dict(a=a,b=b,e=e,shift=shift,cutoff_in_shifted_variable=width,
                difference_coefficients=list(map(str,q)),
                discriminant_min_valuation=minimum)


if __name__=="__main__":
    sys.set_int_max_str_digits(30000)
    states = finite_certificate()
    examples = [example(1,1,2,0),example(2,-17,-2,0),
                example(40,-5,-1,1),example(4,2,-1,7),example(2,12,1,21)]
    receipt = dict(prime=PRIME,period=PERIOD,remainder_modulus=MODULUS,
                   remainders=sum(states.values()),reduced_denominator_counts=states,
                   examples=examples)
    path = Path(__file__).with_name("mixed11-receipt.json")
    path.write_text(json.dumps(receipt,indent=2)+"\n")
    print("verified",sum(states.values()),"cyclic remainders and",len(examples),"exact polynomials")
