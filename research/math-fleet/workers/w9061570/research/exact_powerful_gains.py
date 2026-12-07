"""Exact small-support maxima for decimal prime-factorization gains."""
from pathlib import Path
from fractions import Fraction
from math import prod
import json

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def maximum(power, mandatory, forbidden):
    primes = [p for p in SMALL if p not in forbidden and 10**(len(str(p))+1) > p**power]
    best = Fraction(0)
    witness = None
    cases = 0
    for mask in range(1 << len(primes)):
        support = [p for index, p in enumerate(primes) if mask >> index & 1]
        if not mandatory <= set(support):
            continue
        code = int(''.join(str(p)+str(power) for p in support) or '0')
        number = prod(p**power for p in support)
        gain = Fraction(code+1, number)
        cases += 1
        if gain > best:
            best, witness = gain, [support, code, number]
    return dict(minimum_exponent=power, small_positive_primes=primes,
                mandatory=sorted(mandatory), forbidden=sorted(forbidden),
                subsets=cases, maximum_gain=str(best), witness=witness)

def main():
    rows = {
        'powerful_even': maximum(2, {2}, set()),
        'powerful_even_no_five': maximum(2, {2}, {5}),
        'powerful_odd_no_five': maximum(2, set(), {2, 5}),
        'cube_full': maximum(3, set(), set()),
    }
    assert rows['cube_full']['maximum_gain'] == '389/36'
    Path('exact-powerful-gains.json').write_text(json.dumps(rows, indent=2)+'\n')
    print({key: value['maximum_gain'] for key, value in rows.items()})

if __name__ == '__main__':
    main()
