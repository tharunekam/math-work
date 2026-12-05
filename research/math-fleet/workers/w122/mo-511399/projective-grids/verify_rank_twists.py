"""Verify rational points and rank lower bounds on the five conic-generated twists."""
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)

def is_square(value):
    return value >= 0 and isqrt(value.numerator)**2 == value.numerator and isqrt(value.denominator)**2 == value.denominator

def mask(value):
    assert value
    numerator, denominator = abs(value.numerator), value.denominator
    code = int(value < 0)
    for bit, prime in enumerate(PRIMES, 1):
        parity = 0
        while numerator % prime == 0:
            numerator //= prime
            parity ^= 1
        while denominator % prime == 0:
            denominator //= prime
            parity ^= 1
        code |= parity << bit
    return code

def verify(row):
    a,b,c = row['abc']
    chosen,pole,marks = row['r']
    pole = Fraction(pole)
    marks = list(map(Fraction,marks))
    assert len(set(marks)) == len(marks)
    assert all(is_square((1+a*x)*(1+b*x)*(1+c*x)) for x in marks)
    roots = [None, -Fraction(1,a), -Fraction(1,b), -Fraction(1,c)]
    transformed = sorted(Fraction(0) if e is None else 1/(e-pole) for i,e in enumerate(roots) if i != chosen)
    low, _, high = transformed
    es = [(e-low)/(high-low) for e in transformed]
    coordinates = [(1/(x-pole)-low)/(high-low) for x in marks]
    surface = lambda x: prod(x-e for e in es)
    twist = surface(coordinates[0])
    assert str(es[1]) == row['v']['shape'] and str(twist) == row['v']['twist']
    assert all(is_square(surface(x)/twist) for x in coordinates)
    roots = [twist*e for e in es]
    words = []
    for x in roots[:2] + [twist*z for z in coordinates]:
        word = 0
        for i,e in enumerate(roots[:2]):
            component = x-e if x != e else prod(e-t for j,t in enumerate(roots) if j != i)
            word = (word << 32) | mask(component)
        words.append(word)
    assert [format(v,'x') for v in words] == row['v']['masks']
    pivots = {}
    for word in words:
        while word:
            leading = word.bit_length()
            if leading not in pivots:
                pivots[leading] = word
                break
            word ^= pivots[leading]
    assert len(pivots) >= 7
    return [row['abc'],str(pole),len(pivots)-2]

if __name__ == '__main__':
    for row in json.loads((ROOT/'rank-five-pole-twists.json').read_text()):
        print(verify(row))
