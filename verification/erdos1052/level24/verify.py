"""Verify primality, modular-power and forced-square certificates using exact integers."""
from functools import cache
import json
from math import isqrt, prod
from pathlib import Path
import sys

def verify(path):
    data = json.loads(Path(path).read_text())
    assert data["base"] == 53
    @cache
    def prime(p):
        assert isinstance(p, int) and p >= 2
        if p < 30000:
            assert all(p % i for i in range(2, isqrt(p) + 1))
            return
        node = data["lucas"][str(p)]
        g, pairs = node["g"], node["factors"]
        assert 1 < g < p and len(set(q for q, e in pairs)) == len(pairs)
        assert all(2 <= q < p and e > 0 for q, e in pairs)
        assert prod(q ** e for q, e in pairs) == p - 1 and pow(g, p - 1, p) == 1
        for q, _ in pairs:
            prime(q)
            assert pow(g, (p - 1) // q, p) != 1
    ds = set()
    for row in data["rows"]:
        k, d, seed, paths, r = (row[name] for name in ("k", "d", "seed", "paths", "terminal"))
        assert k == 24 and d > 0 and d % 2 == 1 and d not in ds
        ds.add(d)
        prime(r)
        assert r not in (2, 53)
        assert pow(53, (1 << k) * d, seed) == seed - 1
        ends = []
        for vertices in paths:
            assert vertices[0] == seed and len(set(vertices)) == len(vertices)
            for p in vertices:
                prime(p)
                assert p not in (2, 53)
            assert all((a + 1) % b == 0 for a, b in zip(vertices, vertices[1:]))
            ends.append(vertices[-1])
        if len(ends) == 1:
            assert (ends[0] + 1) % (r * r) == 0
        else:
            assert len(ends) == 2 and ends[0] != ends[1]
            assert all((p + 1) % r == 0 for p in ends)
    assert len(ds) > 0
    print(f"{len(ds)} certified level-24 odd multipliers: {sorted(ds)}")
if __name__ == "__main__":
    verify(sys.argv[1])
