"""Compare both branches of the segmented search against independent scalar primality checks."""
import argparse
import json
import subprocess
from sympy import isprime


def scalar(a, b, parity):
    fibs = [0,1]
    while fibs[-1] <= b:
        fibs.append(sum(fibs[-2:]))
    shifts = sorted({s + t*t for s in fibs[2:] for t in fibs[2:]
                     if s + t*t <= b-3 and (s%2 or t%2) and (s+t*t)%2 != parity})
    small = [x for x in shifts if x+(1-parity) <= 2**19]
    large = [x for x in shifts if x+(1-parity) > 2**19]
    quick = slow = missed = 0
    for n in range(a+(a%2!=parity), b+1, 2):
        if any(isprime(n-x) for x in small):
            quick += 1
        elif any(isprime(n-x) for x in large):
            slow += 1
        else:
            missed += 1
    return quick,slow,missed


def check(binary, parity):
    label = "odd" if parity else "even"
    samples = [(5, 999), (4094, 4353), (9_999_999_973, 10_000_001_027),
               (21_123_456_738, 21_123_457_399),(99_999_997_990, 100_000_000_007)]
    # Bisect a range known to contain fallback hits, then compare its full scalar result.
    lo, hi = 10_000_000_001, 10_050_000_000
    def fallback_count(a,b):
        line = subprocess.check_output([binary,str(a),str(b),label],text=True).strip().splitlines()[-1]
        return int(dict(x.split('=') for x in line.split())['large_shift_hits'])
    assert fallback_count(lo,hi)>0
    while hi-lo>300:
        mid=(lo+hi)//2
        if fallback_count(lo,mid)>0:
            hi=mid
        else:
            lo=mid+1
    assert scalar(lo,hi,parity)[1]>0
    samples.append((lo,hi))
    receipts=[]
    for a,b in samples:
        out = subprocess.check_output([binary,str(a),str(b),label],text=True).strip().splitlines()[-1]
        items=dict(x.split('=') for x in out.split())
        scanned=tuple(map(int,(items['small_shift_hits'],items['large_shift_hits'],items['uncovered'])))
        expected=scalar(a,b,parity)
        assert scanned==expected,(a,b,scanned,expected)
        receipts.append(dict(low=a,high=b,parity=label,small=expected[0],large=expected[1],missing=expected[2]))
    return receipts


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('binary')
    p.add_argument('parity', choices=['odd','even'], default='odd', nargs='?')
    args=p.parse_args()
    print(json.dumps(check(args.binary, int(args.parity=='odd')),indent=2))
