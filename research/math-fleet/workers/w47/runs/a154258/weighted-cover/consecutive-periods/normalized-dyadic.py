"""Certify a uniform escaping density when every T_p divides three times a power of two.

Pass the verified W47 dyadic-12288-primitive-parts.json archive as positional argument.
The two entries in PHASES represent even and odd input, respectively.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json

PHASES = (((0,2),(2,0),(0,4),(4,0)),
          ((2,2),(2,4),(4,2),(4,4)))
SCALE = 1 << 60
FILTER_PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)


def ceildiv(a,b):
    return (a+b-1)//b


def fibmod(n,p):
    values = [0, 1]
    for _ in range(2,n):
        values.append((values[-1]+values[-2]) % p)
    return values


def values(N,p,phase):
    fib = fibmod(3*N,p)
    for a,b in phase:
        ordin = [fib[a+6*i] for i in range(N//2)]
        squared = [fib[b+6*i]**2 % p for i in range(N//2)]
        for x in ordin:
            for y in squared:
                yield (x+y)%p


def base(phase):
    primes = (3,7,23,47,769,1103,2207,3167)
    assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in primes)
    a,b = 0,1
    for _ in range(96):
        a,b = b,a+b
    for p in (2,*primes):
        while a%p==0:
            a//=p
    assert a==1
    rows = []
    for p in primes:
        masks = defaultdict(int)
        for i,v in enumerate(values(64,p,phase)):
            masks[v] |= 1<<i
        rows.append(list(masks.values()))
    full = (1<<4096)-1
    lower = 4096
    for selected in product(*rows[:3]):
        live = full & ~(selected[0]|selected[1]|selected[2])
        total = live.bit_count() - sum(max((m&live).bit_count() for m in row)
                                      for row in rows[3:])
        lower = min(lower,total)
    assert lower == 1112
    return Fraction(lower,4096)


def density_units(j,m,prime_lower):
    # Upper bound in units 2^-60 on the conditional density of a prime
    # with period m*2^j. The two exact cube-root factors are combined.
    N = 1<<j
    h = m*N//2
    lo,hi = 0,16*SCALE
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3*h**4 >= (3*SCALE)**3*128:
            hi = mid
        else:
            lo = mid
    geometric = max(hi,ceildiv(48*SCALE,prime_lower))
    conditional = ceildiv((9 if m==3 else 4)*geometric,4)
    return min(ceildiv((3 if m==3 else 4)*SCALE,N),conditional)


def small_layers(table):
    totals = [0,0]
    trace = []
    for r in table["rows"]:
        d = r["d"]
        N = d & -d
        j = N.bit_length()-1
        if j < 7:
            continue
        assert j <= 12
        m = d//N
        assert m in (1,3)
        lower = int(r["prime_lower_bound"])
        quota = r["unresolved_prime_count_at_most"]
        amount = [quota*density_units(j,m,lower)]*2
        known = []
        for entry in r["explicit_primes"]:
            p = int(entry)
            if j<=9:
                peaks = [max(Counter(values(N,p,ph)).values()) for ph in PHASES]
                mass = [ceildiv(x*SCALE,N*N) for x in peaks]
                known.append([str(p),peaks])
            else:
                mass = [density_units(j,m,p)]*2
                known.append([str(p),mass])
            amount = [a+b for a,b in zip(amount,mass)]
        totals = [a+b for a,b in zip(totals,amount)]
        trace.append({"d":d,"known":known,"unknown_quota":quota,
                      "unknown_lower":str(lower),"units":amount})
    return totals,trace


def middle_layers():
    rows = []
    total = 0
    for j in range(13,26):
        N = 1<<j
        threshold = N*(1<<18)
        for m in (1,3):
            d = m*N
            possible = []
            for start in (d//2-1,d+1):
                for p in range(start,threshold+1,d):
                    if any(p%q==0 for q in FILTER_PRIMES):
                        continue
                    lucas = 3
                    for _ in range(1,j-2):
                        lucas = (lucas*lucas-2)%p
                    if (lucas if m==1 else lucas*lucas-3)%p==0:
                        possible.append(p)
            # Pure primitive block divides L_(N/4).
            # The mixed block divides L_(N/4)^2-3 and is disjoint from
            # L_(N/4) at odd primes other than 3.
            large = ((40+7*N)*(1 if m==1 else 2)) // (40*(j+18))
            amount = (large*density_units(j,m,threshold) +
                      sum(density_units(j,m,p) for p in possible))
            total += amount
            rows.append({"j":j,"m":m,"trial":threshold,"possible":possible,
                         "large_upper":large,"units":amount})
    return total,rows


if __name__ == "__main__":
    ap=ArgumentParser()
    ap.add_argument("primitive_parts",type=Path)
    args=ap.parse_args()
    table=json.loads(args.primitive_parts.read_text())
    assert table["normalized_M"] == 2048 and table["true_index_period"] == 12288
    low=[base(ph) for ph in PHASES]
    finite,finite_trace=small_layers(table)
    middle,middle_trace=middle_layers()
    tail=Fraction(1,128)+Fraction(9184,2**26)
    surviving=[l-Fraction(f+middle,SCALE)-tail for l,f in zip(low,finite)]
    assert min(surviving)>0
    print(json.dumps({"base":list(map(str,low)),"scale":SCALE,"finite_units":finite,
                      "middle_units":middle,"tail_upper":str(tail),
                      "surviving_lower":list(map(str,surviving)),
                      "finite_layers":finite_trace,"middle_layers":middle_trace},indent=2))
