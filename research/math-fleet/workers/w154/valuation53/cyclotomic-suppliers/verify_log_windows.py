"""Certify rational approximants to log_2(53) for every scale up to 2^2048."""
from fractions import Fraction
from math import gcd
from hashlib import sha256
import json

BITS = 4352
TERMS = 1450
GRID = 1 << BITS
MAX_DENOMINATOR = 1 << 2048


def log_enclosure(a, b):
    # z=(x-1)/(x+1)=a/b.  Floor each term separately and bound the geometric tail.
    n, d = a, b
    acc = 0
    for j in range(TERMS):
        acc += (2*GRID*n)//((2*j+1)*d)
        n *= a*a
        d *= b*b
    tail_num = 2*GRID*n*b*b
    tail_den = (2*TERMS+1)*d*(b*b-a*a)
    tail = (tail_num+tail_den-1)//tail_den
    return Fraction(acc, GRID), Fraction(acc+TERMS+tail, GRID)


def common_convergents(lo, hi):
    pn, pd = 0, 1
    qn, qd = 1, 0
    while True:
        k = lo.numerator//lo.denominator
        if k != hi.numerator//hi.denominator:
            raise ValueError('Logarithm enclosure is too wide')
        p, q = pn+k*qn, pd+k*qd
        yield p,q
        pn, pd, qn, qd = qn,qd,p,q
        lo, hi = 1/(hi-k), 1/(lo-k)


def main():
    a,b = log_enclosure(21,85)
    c,d = log_enclosure(1,3)
    lo,hi = 5+a/d,5+b/c
    previous = None
    largest = Fraction(0)
    worst = None
    values = []
    for p,q in common_convergents(lo,hi):
        assert gcd(p,q) == 1
        assert max(abs(lo*q-p),abs(hi*q-p))*q < 1
        if previous is not None:
            assert previous <= q
            ratio = Fraction(q,previous)
            if ratio > largest:
                largest, worst = ratio, (previous,q)
        values.append(str(q))
        previous = q
        if q >= MAX_DENOMINATOR:
            break
    rows = []
    for bound in (32, 64, 128, 256, 512, 1024, 2048, 4096):
        peak = Fraction(1)
        for a,b in zip(values,values[1:]):
            peak = max(peak,Fraction(int(b),int(a)))
            if int(b)**2 >= 2**bound:
                break
        rows.append([bound, (peak.numerator+peak.denominator-1)//peak.denominator])
    print(json.dumps(dict(count=len(values), max_ratio_by_exponent_bits=rows,
        worst_pair=list(map(str,worst)), final_denominator=values[-1],
        sequence_sha256=sha256(('\n'.join(values)+'\n').encode()).hexdigest()),indent=2))


if __name__ == '__main__':
    main()
