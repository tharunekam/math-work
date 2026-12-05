"""Verify sharp seven-odd-prime bounds for eliminating duplicate prime witnesses."""
from math import gcd, isqrt, prod
import json


def fibonacci(n):
    f = [0, 1]
    for _ in range(n):
        f.append(f[-1]+f[-2])
    return f


def sample(parity, endpoint):
    f = fibonacci(2*endpoint)
    values = []
    for t in range(6, endpoint+1):
        if (t % 3 == 1) == bool(parity):
            values.append(f[2*t-1]+f[t]**2)
        if parity and t % 3 == 1:
            values.append(f[2*t-3]+f[t]**2)
    assert len(set(values)) == len(values)
    return values


def primes_below(n):
    return [p for p in range(2, n) if all(p%d for d in range(2,isqrt(p)+1))]


def large_profiles(values, cutoff):
    # Remove every small prime power, preserving divisibility by each larger prime.
    primes = primes_below(cutoff)
    n = len(values)
    differences = [[0]*n for _ in values]
    for i, a in enumerate(values):
        for j in range(i):
            z = abs(a-values[j])
            for p in primes:
                while z%p == 0:
                    z //= p
            differences[i][j] = differences[j][i] = z

    masks = set()
    for i in range(n):
        divisors = set()
        for z in differences[i]:
            if z <= 1:
                continue
            more = {gcd(z, old) for old in divisors}
            divisors.update(g for g in more if g>1)
            divisors.add(z)
        for g in divisors:
            mask = sum(1<<j for j,z in enumerate(differences[i]) if z%g==0)
            if mask.bit_count()>=3:
                masks.add(mask)
    return masks


def options(values, cutoff):
    groups = []
    for p in primes_below(cutoff):
        if p==2:
            continue
        residues = {}
        for j,z in enumerate(values):
            r = z%p
            residues[r] = residues.get(r,0) | (1<<j)
        groups.extend((p,b) for b in residues.values() if b.bit_count()>=3)
    # Each large-prime profile receives its own independent label. Reusing the
    # same unknown prime across different residues can only enlarge this model.
    groups.extend((-mask,mask) for mask in sorted(large_profiles(values,cutoff)))
    return groups


def possible(open_bits, budget, choices, stats):
    stats["nodes"] += 1
    remaining = open_bits.bit_count()
    if remaining<=2*budget:
        return True
    if not budget:
        return False
    live = [(col,mask,(open_bits&mask).bit_count()) for col,mask in choices]
    live = sorted((row for row in live if row[2]>=3),key=lambda row:-row[2])
    capacities = {}
    for col, mask, count in live:
        capacities.setdefault(col,count)
    upper = sum(sorted([*capacities.values(), *([2]*budget)],reverse=True)[:budget])
    if upper < remaining:
        stats["capacity_cuts"] += 1
        return False
    for j,(col,mask,count) in enumerate(live):
        if count*budget < remaining:
            break
        later = [(p,b) for p,b,_ in live[j+1:] if p!=col]
        if possible(open_bits & ~mask,budget-1,later,stats):
            return True
    return False


def check_lower(parity):
    values = sample(parity,144)
    groups = options(values,160)
    stats = {"nodes":0, "capacity_cuts":0}
    assert not possible((1<<len(values))-1,6,groups,stats)
    print(json.dumps({"input_parity":parity,"shifts":len(values),"options":len(groups),
                      "six_odd_primes_possible":False,**stats},sort_keys=True))


def check_upper(r,m,primes,T,seed):
    assert len(primes)==len(set(primes)) and m==2*prod(primes)
    assert all(p%2 and p in primes_below(p+1) for p in primes)
    assert 0<=r<m and T%3==0
    f = fibonacci(2*T+3)
    assert (f[T]%m,f[T+1]%m)==(0,1)
    shifts = [9,14,17,22,30,59]
    for k in range(T):
        t=k+T
        # Reduce both positive Fibonacci indices by the certified period.
        shifts.append(f[(2*t-1)%T]+f[t%T]**2)
        if t%3==1:
            shifts.append(f[(2*t-3)%T]+f[t%T]**2)
    for d in shifts:
        c = (r-d)%m
        assert gcd(c,m)>1 and c not in primes
    s,t = seed
    d = f[s]+f[t]**2
    assert min(s,t)>=2 and (f[s]%2 or f[t]%2) and gcd(r-d,m)==1
    print(json.dumps({"r":r,"m":m,"odd_prime_factors":len(primes),
                      "period":T,"all_profiles_verified":len(shifts),"seed_shift":d},sort_keys=True))


if __name__ == "__main__":
    check_lower(0)
    check_lower(1)
    check_upper(98400744,179096610,[3,5,7,11,31,41,61],240,(2,3))
    check_upper(65570944797,91092620514,[3,7,17,23,47,107,1103],288,(2,4))
    check_upper(284526861,4119222030,[3,5,7,11,23,31,41,61],240,(2,7))
