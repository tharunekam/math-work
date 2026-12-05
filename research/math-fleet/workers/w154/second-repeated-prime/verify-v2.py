"""Verify the two-repeated-prime certificate using integer arithmetic alone."""
from collections import Counter
from math import gcd, prod
from pathlib import Path
import json

DIR = Path(__file__).resolve().parent


def verify(data):
    assert data['schema'] == 'odd-force-v2' and data['base'] == '53'
    primes = set()
    for entry in data['primes']:
        p, z = int(entry['prime']), int(entry['witness'])
        factors = list(map(int, entry['factors']))
        assert p not in primes
        if p == 2:
            assert z == 1 and not factors
        else:
            assert p > 2 and all(t in primes for t in factors) and prod(factors) == p-1
            assert pow(z, p-1, p) == 1
            assert all(gcd(pow(z,(p-1)//t,p)-1,p) == 1 for t in set(factors))
        primes.add(p)
    children = {}
    for s, raw in data['factors'].items():
        p = int(s)
        factors = tuple(map(int,raw))
        assert p in primes and all(q in primes and 2 < q < p for q in factors)
        odd = p+1
        while odd % 2 == 0:
            odd //= 2
        assert prod(factors) == odd
        children[p] = factors

    def demands(seeds, stop, traverse_repeated=False):
        need = Counter(seeds)
        # Process in descending order. All successors q | p+1 are strictly smaller.
        vertices = sorted(children, reverse=True)
        for p in vertices:
            if not need[p] or p == 53 or p == stop and not traverse_repeated:
                continue
            need.update(children[p])
        assert all(p == 53 or p == stop or p in children for p in need)
        return need

    def permits(seeds, stop, traverse_repeated=False):
        need = demands(seeds,stop,traverse_repeated)
        return all(v == 1 or p in (53,stop) for p,v in need.items())

    def layer(base, k, stated):
        ss = list(map(int,stated))
        assert len(set(ss)) == len(ss) and ss
        assert all(p in primes and p > 2 and pow(base, 2**k, p) == p-1 for p in ss)
        return ss

    # The order-52 congruence implies that a multiple of 53 in 2^a+1
    # brings the distinct 2 mod 3 prime 5 into the same source.
    assert pow(2,52,53) == 1 and [a for a in range(52) if pow(2,a,53)==52] == [26]
    def source_three(need,r):
        if 3 not in need or r == 3:
            return False
        if r % 3 == 1:
            return True
        # If ord_r(2) divides 2h for an odd h, then 2^a != -1 mod r for even a.
        h={11:5,281:35}.get(r,0)
        return bool(h and h%2==1 and pow(2,2*h,r)==1)

    first = {}
    for row in data['primary']:
        k = row['k']
        assert k not in first and k >= 0
        ss = layer(53,k,row['seeds'])
        vertices = demands(ss,0)
        assert not permits(ss,0)
        choices = {p for p in vertices if p != 53 and permits(ss,p)}
        assert choices == set(map(int,row['candidates']))
        assert {r for r in choices if permits(ss,r,True)} == set(map(int,row['odd']))
        allowed = {r for r in choices if not source_three(demands(ss,r),r)}
        odd_final = {r for r in allowed if permits(ss,r,True) and not source_three(demands(ss,r,True),r)}
        assert allowed == set(map(int,row['valid']))
        assert odd_final == set(map(int,row['oddFinal']))
        first[k] = (ss,allowed)

    triples = set()
    for row in data['secondary']:
        k,r,j = row['k'],int(row['r']),row['j']
        identity=(k,r,j)
        assert identity not in triples and j > 0 and r in first[k][1]
        triples.add(identity)
        ss = layer(r,j,row['seeds'])
        need = demands(first[k][0]+ss,r)
        obstruction = row['obstruction']
        if 'square' in obstruction:
            q=int(obstruction['square'])
            assert q not in (53,r) and need[q] >= 2
        else:
            assert obstruction.get('sourceThree') is True and source_three(need,r)
    return {"primary_levels":len(first), "impossible_levels": sorted(k for k,(_,r) in first.items() if not r),
            "secondary_exclusions":len(triples), "proved_prime_certificates":len(primes),
            "verified_successor_factorizations":len(children),
            "level_23_second_exponent_exclusions": sorted(j for k,_,j in triples if k==23)}


if __name__ == '__main__':
    print(json.dumps(verify(json.loads((DIR/'certificate-v2.json').read_text())),indent=2))
