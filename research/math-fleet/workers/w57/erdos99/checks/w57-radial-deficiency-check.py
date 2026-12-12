"""Exact discrete regression of radial matching and shell scalar bounds.
Not a proof of geometric claims or of the external packing theorems.
"""
from itertools import combinations_with_replacement
from fractions import Fraction as F
from functools import lru_cache
import json, sys
from pathlib import Path

pools = [a for n in range(5) for a in combinations_with_replacement(range(5), n)]
radial_tests = 0
for sites in pools:
    for labels in pools:
        for eps in range(3):
            q = max([0] + [sum(s <= r for s in sites) - sum(l <= r+eps for l in labels) for r in sites])
            @lru_cache(None)
            def match(i, used):
                if i == len(sites):
                    return 0
                ans = match(i+1, used)
                for j, l in enumerate(labels):
                    if not (used >> j) & 1 and l <= sites[i] + eps:
                        ans = max(ans, 1 + match(i+1, used | (1 << j)))
                return ans
            assert q == len(sites) - match(0, 0), (sites, labels, eps, q)
            assert all(l <= s+eps for s, l in zip(sites[q:], labels))
            assert len(labels) >= len(sites)-q
            radial_tests += 1
scalar_tests = 0
for R in [F(80), F(161,2), F(100), F(1000), F(200001), F(10**8)]:
    for j in range(101):
        eta = F(j, 10000)
        a = (eta+F(1,4))/R
        X = eta+1/(4*R)
        assert (R+eta)/(8*R) < F(1,4)
        assert (1+a)**2 * (1+eta)**2 / 4 <= F(1,4)+X
        assert F(3,4)-X > F(4,5)**2
        # h>1/2 implies h-sqrt(h^2-X)<=2X; coarse positive branch test
        assert F(4,5)-2*X > 2*eta+F(1,4)
        assert (1+4*eta**2)**2*(1-4*eta**2) >= 1
        assert F(22,7)*4*eta <= 1  # pi < 22/7, used in coefficient 13 eta
        for k in range(11):
            eps = F(k,1000)
            delta = 3*eta+eps+1/R
            assert delta < F(4,5)
            assert 2*R-2+2*delta >= 1
            scalar_tests += 1
receipt = {'python': sys.version.split()[0], 'radial_matching_cases': radial_tests,
           'shell_scalar_cases': scalar_tests, 'discrepancies': 0,
           'scope': 'finite exact rational arithmetic and exhaustive maximum matching; not a geometry or Lean verification'}
print(json.dumps(receipt, indent=2))
Path(__file__).with_suffix('.json').write_text(json.dumps(receipt, indent=2)+'\n')
