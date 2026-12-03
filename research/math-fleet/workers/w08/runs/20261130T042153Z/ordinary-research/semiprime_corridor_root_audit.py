"""Independent exact arithmetic checks of the coefficient-c semiprime criteria.

Finite checks support the ordinary proofs; they do not establish joint existence.
"""
from bisect import bisect_right
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json

LIMIT = 160000
sieve = bytearray(b'\x01') * (LIMIT + 1)
sieve[:2] = b'\x00\x00'
for a in range(2, int(LIMIT ** 0.5) + 1):
    if sieve[a]:
        sieve[a*a::a] = b'\x00' * ((LIMIT-a*a)//a + 1)
primes = [a for a in range(2, LIMIT+1) if sieve[a]]

def payment(n, p):
    result = 0
    power = p
    while power <= 2*n:
        result += (2*n)//power - 2*(n//power)
        power *= p
    return result

rows = []
for c in range(1, 26):
    start = bisect_right(primes, 4*c*c)
    selected = [primes[start+i] for i in (0, 1, 4)]
    checked = paid = narrow = broad = outside = 0
    for p in selected:
        for q in primes[bisect_right(primes, p):bisect_right(primes, 2*c*p + 100)]:
            n = c*p*q + c - 1
            vp, vq = payment(n, p), payment(n, q)
            criterion = q < 2*c*p and 2*((c*q) % p) > p and 2*((c*p) % q) > q
            assert (vp >= 1 and vq >= 1) == criterion, (c,p,q,n,vp,vq)
            if q < 2*c*p:
                assert vp in (0, 1) and vq in (0, 1)
            else:
                assert vq == 0
                outside += 1
            t = q-p
            is_narrow = (2*c-1)*t < p < 2*c*t
            if is_narrow:
                assert criterion
                narrow += 1
            a = (c*q)//p
            is_broad = c*c <= a < 2*c*c and (2*a+1)*p < 2*c*q < 2*(a+1)*p
            if is_broad:
                assert criterion
                broad += 1
            checked += 1
            paid += criterion
    rows.append(dict(c=c,primes_p=selected,checked_pairs=checked,both_paid=paid,
                     narrow_corridor_pairs=narrow,broad_corridor_pairs=broad,
                     beyond_ratio_boundary=outside))

out = dict(status='all_finite_checks_passed',reviewer='/root',
           checked_at=datetime.now(timezone.utc).isoformat(),
           method='Independent factorial-floor valuation sums and exact integer ratio inequalities',
           rows=rows,checked_pairs=sum(r['checked_pairs'] for r in rows),
           scope='Local two-prime payment only; neither simultaneous endpoint existence nor a Lean verdict',
           script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
Path(__file__).with_name('SEMIPRIME_CORRIDOR_ROOT_AUDIT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k != 'rows'}))
