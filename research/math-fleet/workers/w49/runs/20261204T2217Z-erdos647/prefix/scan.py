"""Size-aware thirteen-shift sieve on every wheel multiple up to 10^13."""
from math import gcd, isqrt
from hashlib import sha256
from pathlib import Path
import json

W = 360360
SHIFTS = (1, 2, 3, 4, 6, 12, 8, 24, 5, 9, 10, 18, 20)
PRIMES = [p for p in range(17, 65522) if all(p%d for d in range(2, isqrt(p)+1))]
BANDS = [97368] + [10**j for j in range(6,14)]


def covered_by(n, k, p, start):
    return (k*p)**2 + k < W*start and (n-k) % p == 0


def scan(lo, hi):
    start, end = lo // W + 1, hi // W
    flags = bytearray([1])*(end-start+1)
    base_active = []
    useful_base = []
    for p in PRIMES:
        if p > 997:
            break
        inv = pow(W, -1, p)
        active = False
        changed = False
        for k in SHIFTS:
            if (k*p)**2 + k < W*start:
                r = (k*inv-start) % p
                previous = flags[r::p]
                changed = changed or 1 in previous
                flags[r::p] = bytes(len(previous))
                active = True
        if active:
            base_active.append(p)
        if changed:
            useful_base.append(p)
    exceptions = [start+i for i,v in enumerate(flags) if v]
    hits, others = [], []
    for t in exceptions:
        found = next(((k,p) for p in PRIMES if p > 997
                      for k in SHIFTS if covered_by(W*t, k, p, start)), None)
        if found is not None:
            hits.append((t, *found))
        else:
            others.append(t)
    return {'lo_exclusive':lo, 'hi_inclusive':hi, 'start_t': start, 'end_t':end, 'count':len(flags),
            'base_eligible_primes':len(base_active), 'base_max_prime':max(base_active),
            'base_sha256':sha256(flags).hexdigest(), 'base_survivors':len(exceptions),
            'rule_primes': sorted(set(useful_base) | {p for _,_,p in hits}),
            'exception_hits':hits, 'direct':others}


if __name__ == '__main__':
    stages = [scan(lo,hi) for lo,hi in zip(BANDS,BANDS[1:])]
    out = {'W':W, 'shifts':SHIFTS, 'stages':stages}
    Path(__file__).with_name('stages.json').write_text(json.dumps(out, indent=2)+'\n')
    for s in stages:
        print(s['lo_exclusive'],s['hi_inclusive'],s['start_t'],s['end_t'],s['count'],s['base_eligible_primes'],s['base_survivors'],len(s['exception_hits']),s['direct'])
