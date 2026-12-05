"""Verify the 59-primorial gap and optimal adaptive split depths using integers."""
import json
from collections import Counter
from itertools import product
from math import gcd, prod
from pathlib import Path

LENGTH = 118
PRIMES = tuple(p for p in range(2,60) if all(p % d for d in range(2,p)))
SITES = range(1,LENGTH+1)

def local_check(fixed, cert, reflect, kind):
    assert cert['type'] == kind
    remaining = set(PRIMES) - fixed.keys()
    sites = {n for n in SITES if all(n % p != r for p, r in fixed.items())}
    if kind == 'weights':
        weights = {}
        for n, w in cert['sites']:
            n = LENGTH+1-n if reflect else n
            assert n in sites and n not in weights and type(w) is int and w > 0
            weights[n] = w
        capacity = 0
        for p in remaining:
            rows = [0]*p
            for n, w in weights.items():
                rows[n % p] += w
            capacity += max(rows)
        assert capacity < sum(weights.values())
        return
    scale = cert['denominator']
    assert type(scale) is int and scale > 0
    rows = {}
    for p, r, w in cert['rows']:
        assert p in remaining and type(r) is int and 0 <= r < p
        r = (LENGTH+1-r) % p if reflect else r
        assert (p,r) not in rows and type(w) is int and w > 0
        rows[p,r] = w
    assert all(sum(rows.get((p,r),0) for r in range(p)) <= scale for p in remaining)
    assert all(sum(rows.get((p,n % p),0) for p in remaining) >= scale for n in sites)

def check_tree(fixed, node, reflect, split_counts):
    if 'prime' not in node:
        local_check(fixed,node,reflect,'weights')
        return 0
    p = node['prime']
    assert p in PRIMES and p not in fixed and len(node['children']) == p
    split_counts[p] += 1
    depths = []
    for r, child in enumerate(node['children']):
        actual_r = (LENGTH+1-r) % p if reflect else r
        depths.append(check_tree(fixed | {p:actual_r}, child, reflect, split_counts))
    return 1+max(depths)

def verify(data):
    assert data['length'] == LENGTH and len(data['lower_witness']) == len(PRIMES)
    witness = dict(zip(PRIMES,data['lower_witness']))
    assert all(type(r) is int and 0 <= r < p for p,r in witness.items())
    assert all(any(n % p == r for p,r in witness.items()) for n in range(1,LENGTH))
    period = prod(PRIMES)
    # Let phase equal the negative of the covering residues simultaneously.
    phase = sum(-r*(period//p)*pow(period//p,-1,p) for p,r in witness.items()) % period
    assert gcd(phase,period) == gcd(phase+LENGTH,period) == 1
    assert all(gcd(phase+n,period)>1 for n in range(1,LENGTH))
    seen = {}
    splits = Counter()
    for cert in data['profiles']:
        profile = cert['profile']
        assert len(profile)==3 and profile[0]==0
        for reflected in (False,True):
            fixed = {}
            for p,r in zip(PRIMES,profile):
                assert type(r) is int and 0 <= r < p
                fixed[p] = (LENGTH+1-r) % p if reflected else r
            key = tuple(fixed.values())
            assert key not in seen
            depth = check_tree(fixed,cert['tree'],reflected,splits)
            if depth == 1:
                local_check(fixed,cert['lower'],reflected,'fractional')
                if cert['tree']['prime'] != 7:
                    r, proof = cert['blocked_at_seven']
                    assert type(r) is int and 0 <= r < 7
                    actual_r = (LENGTH+1-r) % 7 if reflected else r
                    local_check(fixed | {7:actual_r},proof,reflected,'fractional')
            elif depth == 2:
                blocked = {int(p):v for p,v in cert['blocked'].items()}
                assert set(blocked) == set(PRIMES)-fixed.keys()
                for p,(r,proof) in blocked.items():
                    assert type(r) is int and 0<=r<p
                    actual_r = (LENGTH+1-r) % p if reflected else r
                    local_check(fixed | {p:actual_r},proof,reflected,'fractional')
            else:
                assert depth == 0
            seen[key] = depth
    assert set(seen) == set(product(range(2),range(3),range(5)))
    return period,phase,Counter(seen.values()),splits

if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('certificates59.json').read_text())
    period,phase,depths,splits = verify(data)
    print(f'Y(59) = 117. The primorial is {period}. Consecutive units are {phase} and {phase+LENGTH}.')
    print(f'Minimum further splitting depth over all 30 initial profiles: {dict(sorted(depths.items()))}.')
    print(f'Split primes in the supplied trees (including reflected profiles): {dict(sorted(splits.items()))}.')
