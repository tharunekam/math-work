"""Compare both branches of the segmented search against independent scalar primality checks."""
import argparse
import json
import subprocess
from sympy import isprime


def scalar(a, b):
    fibs = [0,1]
    while fibs[-1] <= b:
        fibs.append(sum(fibs[-2:]))
    odds = [f for f in fibs[2:] if f%2]
    shifts = sorted({s + t*t for s in odds for t in odds if s + t*t <= b-3})
    small = [x for x in shifts if x <= 2**19]
    large = [x for x in shifts if x > 2**19]
    quick = slow = missed = 0
    for n in range(a | 1, b+1, 2):
        if any(isprime(n-x) for x in small):
            quick += 1
        elif any(isprime(n-x) for x in large):
            slow += 1
        else:
            missed += 1
    return quick,slow,missed


def check(binary):
    samples = [(5, 999), (4094, 4353), (9_999_999_973, 10_000_001_027),
               (21_123_456_738, 21_123_457_399),(99_999_997_990, 100_000_000_007)]
    # Bisect a range known to contain fallback hits, then compare its full scalar result.
    lo, hi = 10_000_000_001, 10_010_000_000
    def fallback_count(a,b):
        line = subprocess.check_output([binary,str(a),str(b)],text=True).strip().splitlines()[-1]
        return int(dict(x.split('=') for x in line.split())['large_shift_hits'])
    assert fallback_count(lo,hi)>0
    while hi-lo>300:
        mid=(lo+hi)//2
        if fallback_count(lo,mid)>0:
            hi=mid
        else:
            lo=mid+1
    assert scalar(lo,hi)[1]>0
    samples.append((lo,hi))
    receipts=[]
    for a,b in samples:
        out = subprocess.check_output([binary,str(a),str(b)],text=True).strip().splitlines()[-1]
        items=dict(x.split('=') for x in out.split())
        scanned=tuple(map(int,(items['small_shift_hits'],items['large_shift_hits'],items['uncovered'])))
        expected=scalar(a,b)
        assert scanned==expected,(a,b,scanned,expected)
        receipts.append(dict(low=a,high=b,small=expected[0],large=expected[1],missing=expected[2]))
    return receipts


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('binary')
    print(json.dumps(check(p.parse_args().binary),indent=2))
