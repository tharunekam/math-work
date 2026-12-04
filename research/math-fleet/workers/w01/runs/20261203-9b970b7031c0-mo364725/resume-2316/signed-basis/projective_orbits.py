"""Exact orbit incidence of actual 5-sets under PGL(2,q), q prime."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
import json
import sys


def build(q):
    inv = [0] + [pow(i, -1, q) for i in range(1, q)]
    def bracket(a,b):
        if a==q:
            return 1
        if b==q:
            return -1
        return a-b
    @lru_cache(None)
    def orbit(s):
        keys = Counter()
        for a,b,c in permutations(s,3):
            v = [(bracket(z,b)*bracket(c,a)*inv[(bracket(z,a)*bracket(c,b))%q])%q
                 for z in s if z not in (a,b,c)]
            keys[tuple(sorted(v))] += 1
        key = min(keys)
        return key, keys[key]
    def representatives(n):
        reps = {}
        for t in combinations(range(2,q),n-3):
            k,s = orbit((0,1,q)+t)
            reps[k]=s
        return reps
    rows, cols = representatives(4), representatives(5)
    g = q*(q*q-1)
    rs = {k:g//v for k,v in rows.items()}
    cs = []
    for k,st in sorted(cols.items()):
        f=g//st
        incid = Counter(orbit(t)[0] for t in combinations((0,1,q)+k,4))
        degrees = {r[0]:f*n//rs[r] for r,n in incid.items()}
        assert all(f*n == degrees[r[0]]*rs[r] for r,n in incid.items())
        cs.append({"key":k,"facets":f,"degrees":degrees})
    assert sum(rs.values()) == comb(q+1,4)
    assert sum(c["facets"] for c in cs)==comb(q+1,5)
    return {"q":q,"rows":{k[0]:n for k,n in rs.items()},"columns":cs}


if __name__=="__main__":
    print(json.dumps(build(int(sys.argv[1])),indent=2))
