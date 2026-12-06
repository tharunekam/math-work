"""Verify every boundary pair at the least winning index, independently of the CRT construction."""
from math import gcd
import json
from pathlib import Path

here = Path(__file__).parent
rows = {r['k']: r for r in json.loads((here/'certificates.json').read_text())}
for shell in json.loads((here/'unique-boundaries.json').read_text()):
    k = shell['k']
    r = rows[k]
    p, n, modulus = map(int, (r['p'], r['first_input'], r['cover_modulus']))
    f = [0, 1]
    while len(f) <= 2*k:
        f.append(f[-1]+f[-2])
    totals = [0]*5
    for j, box in enumerate(shell['boxes']):
        h = r['least_max_indices'][j]
        assert (box['height'],box['offset']) == (h,j)
        extra = {(s,t):d for s,t,d in box['extra_divisors']}
        fermat = {tuple(st) for st in box['fermat_base2']}
        winners = []
        for s in range(2,h+1):
            for t in range(2,h+1):
                if max(s,t) != h or not (f[s]%2 or f[t]%2):
                    continue
                R = n+j-f[s]-f[t]*f[t]
                assert R > modulus > 2
                if R == p:
                    winners.append([s,t])
                    totals[0] += 1
                elif R % 2 == 0:
                    totals[1] += 1
                elif gcd(R,modulus) > 1:
                    totals[2] += 1
                elif (s,t) in extra:
                    d = extra.pop((s,t))
                    assert 1 < d < R and R % d == 0
                    totals[3] += 1
                else:
                    assert (s,t) in fermat and pow(2,R-1,R) != 1
                    fermat.remove((s,t))
                    totals[4] += 1
        assert not extra and not fermat
        assert winners == [box['winner']]
    print(f"k={k} distinct_winners={totals[0]} even={totals[1]} "
          f"CRT={totals[2]} extra_divisor={totals[3]} Fermat={totals[4]}")
