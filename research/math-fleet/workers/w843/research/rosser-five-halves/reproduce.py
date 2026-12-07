"""Independent integer upper estimate for both alternately truncated sieve polynomials."""
from fractions import Fraction
from pathlib import Path
import json
import sys


def up(a, b):
    return -(-a // b)


def compute(stop, count=512, first=3, budget=1229, bits=96, observe=None):
    one = 1 << bits
    levels = {(0, 0): one}
    inverse = one
    error = transitions = discarded = 0
    history = []
    for band in reversed(range(first, count)):
        denominator = 125*band
        inverse = up(inverse*denominator, denominator-139)
        future = dict(levels)
        for (cost, parity), initial in levels.items():
            coefficient = initial
            selected = 0
            while True:
                selected += 1
                coefficient = up(coefficient*139, denominator*selected)
                total = cost + selected*(band+1)
                next_parity = (parity+selected)%2
                transitions += 1
                if next_parity == stop and 5*total+12*(band+1) > 5*budget:
                    error += up(coefficient*inverse, one)
                    discarded += 1
                    break
                assert total <= budget
                key = total, next_parity
                future[key] = future.get(key, 0) + coefficient
        levels = future
        if observe is not None:
            observe(band, levels, inverse, error, transitions, discarded)
        if band%32 == 0 or band == first:
            history.append(dict(j=band,ratio=str(inverse),loss=str(error)))
    return dict(M=count,low=first,D=budget,bits=bits,stopParity=stop,scale=str(one),
                upper=str(error),transitions=transitions,first_discarded=discarded,history=history)


def fixtures():
    charges = [7,7,6,5,5,5,4,4,4]

    def walk(values, stop, budget):
        def visit(i, cost, parity):
            if i == len(values):
                return 1, 0, 1
            keep, dropped, exact = visit(i+1, cost, parity)
            v = values[i]
            charge = charges[i]
            new = cost+charge
            if 1-parity == stop and 5*new+12*charge > 5*budget:
                take, lost = 0, exact
            else:
                take, lost, same = visit(i+1, new, 1-parity)
                assert same == exact
            return keep-v*take, dropped+v*lost, (1-v)*exact
        return visit(0,0,0)

    samples = 0
    for budget in (12,15,18):
        for stop in (0,1):
            bounds = compute(stop,7,3,budget)
            k,e,p = walk([Fraction(1,19+i) for i in range(9)],stop,budget)
            assert k + (-1)**stop*e == p
            assert e/p <= Fraction(int(bounds['upper']),int(bounds['scale']))
            for mask in range(512):
                k,e,p = walk([(mask>>i)&1 for i in range(9)],stop,budget)
                assert k + (-1)**stop*e == p and e >= 0 and p == int(mask==0)
                samples += 1
    return samples


if __name__ == '__main__':
    assert fixtures() == 3072
    saved = json.loads(Path(sys.argv[1]).read_bytes())
    assert compute(0) == saved['lower']
    assert compute(1) == saved['upper']
    q = 2**96
    margin = 32*(q-int(saved['lower']['upper']))-(q+int(saved['upper']['upper']))
    assert margin == 126673156056679048879997809896 and margin > q
    assert 2*5*Fraction(4,5)**5/120/(1-Fraction(4,5)**2/42) < Fraction(1,32)
    assert (1229+31)*1025+16384 < 5*524288//2
    print('Both full dynamic programs and all 3,072 boolean/six rational fixtures passed.')
