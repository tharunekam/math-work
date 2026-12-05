"""Enumerate shape-normalized triples by reduced middle-to-smallest coefficient ratio."""
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import gzip
import json
import sys

def model(B, C, p, q):
    delta = C - B
    L = C * p - delta * q
    if L <= 0:
        return None
    # (p,q)=(B,C)=1, so the three factors are pairwise coprime.
    d = gcd(B, q - p) * gcd(delta, p) * gcd(C, q)
    if d != gcd(L, B * p * q):
        raise ArithmeticError((B, C, p, q, L, d))
    a, b, c = p * (L // d), q * (L // d), (B * p * q) // d
    assert a < b < c and gcd(a,b,c) == 1 and C*c*(b-a) == B*b*(c-a)
    return a,b,c

def main(shapes, height, receipt):
    opener = gzip.open if shapes.endswith('.gz') else open
    with opener(shapes,'rt') as stream:
        ratios=sorted(map(Fraction,json.load(stream)))
    digest, num, biggest, smallest_at_least = sha256(), 0, 0, 0
    for ratio in ratios:
        B,C=ratio.numerator,ratio.denominator
        for q in range(2,height+1):
            for p in range((C-B)*q//C+1,q):
                if gcd(p,q) != 1:
                    continue
                a,b,c = model(B,C,p,q)
                row = f'{a} {b} {c}\n'
                digest.update(row.encode('ascii'))
                sys.stdout.write(row)
                num += 1
                biggest = max(biggest,c)
                smallest_at_least += a > 2**64
    Path(receipt).write_text(json.dumps(dict(shapes=len(ratios),q_max=height,num_models=num,
        maximum_coefficient=biggest,models_with_minimum_above_uint64=smallest_at_least,
        coefficient_stream_sha256=digest.hexdigest()),indent=2)+'\n')

if __name__=='__main__':
    main(sys.argv[1],int(sys.argv[2]),sys.argv[3])
