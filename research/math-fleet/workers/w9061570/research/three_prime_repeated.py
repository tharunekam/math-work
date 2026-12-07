"""Exact digit-interval and congruence search with three distinct prime factors."""
from collections import Counter
from math import isqrt
import json
from pathlib import Path

q_bound = 24000
primes = bytearray(b'\1') * (q_bound + 1)
primes[:2] = b'\0\0'
for d in range(2, isqrt(q_bound) + 1):
    if primes[d]:
        primes[d*d::d] = bytes((q_bound-d*d)//d+1)

def place(n):
    return 10**len(str(n))

summary = Counter()
per_exponent = {}
fixed = []
# The independent complete 37-smooth proof covers all q below 41.
for q in range(41, q_bound + 1):
    if not primes[q]:
        continue
    L = len(str(q))
    for e in range(2, 6):
        m = q**e
        shift = place(q)*place(e)
        if m >= shift * 100**2 or q**(e-1) >= 10**6 * e:
            continue
        row = per_exponent.setdefault(e, Counter())
        row['terminal_primes'] += 1
        suffix = place(e)*q+e
        rem = -suffix * pow(shift,-1,m) % m
        cells = []
        for i in range(2):
            item = []
            for width in range(1, L + 1):
                lower = max(2,10**(width-1))
                upper = min(q-1,10**width-1)
                if i == 0 and e % 2 == 0:
                    if width != 1:
                        continue
                    lower = upper = 2
                elif e % 2 == 1:
                    lower=max(lower,3)
                for a in range(1,31):
                    c = place(a)
                    if lower**a * m < shift * 10**width * c * 100:
                        item.append((lower,upper,10**width,a,c))
            cells.append(item)
        for p0,p1,P,a,A in cells[0]:
            for r0,r1,R,b,B in cells[1]:
                if p0>=r1 or p0**a*r0**b*m>=shift*P*A*R*B:
                    continue
                lo,hi=(p0*A+a)*R, (p1*A+a+1)*R
                t0=(rem-b)*pow(B,-1,m)%m
                for t in range(lo+(t0-lo)%m,hi,m):
                    row['congruent_rows']+=1
                    head,r=divmod(t,R)
                    p,a0=divmod(head,A)
                    if a0!=a or not (p0<=p<=p1 and r0<=r<=r1 and p<r and primes[p] and primes[r]):
                        continue
                    row['ordered_prime_parses']+=1
                    n=(t*B+b)*shift+suffix
                    assert n==int(f'{p}{a}{r}{b}{q}{e}') and n%m==0
                    if n==p**a*r**b*m:
                        fixed.append([p,a,r,b,q,e,n])
for e,c in per_exponent.items():
    summary.update(c)
report={'q_below_41':'independent complete 37-smooth search','q_through':q_bound,'details':per_exponent,'totals':summary,'fixed_points':fixed}
Path('three-prime-repeated.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(report,sort_keys=True))
