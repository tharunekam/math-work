"""Certify that the named squared distances are nonzero and pairwise distinct at every conjugate."""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from anchor_heron_bezout import inverse, minus, polynomial


def primitive(p):
    if not p:
        raise ValueError("duplicate or zero label")
    denom = lcm(*(c.denominator for c in p))
    coeff = [int(c*denom) for c in p]
    factor = gcd(*coeff) * (1 if coeff[-1] > 0 else -1)
    return tuple(x//factor for x in coeff), Fraction(factor, denom)


def run(folder):
    nine = json.loads((folder/"solutions9.json").read_text())["by_pattern"]
    ten = json.loads((folder/"solutions10.json").read_text())
    rows = json.loads((folder/"gram-orbits.json").read_text())
    pool, orbits, totals = {}, [], {}
    for row in rows:
        n, p, o = [row[k] for k in ("n","pattern","orbit")]
        solution = nine[p]["solutions"][o] if n == 9 else ten[p][o]
        labels = list(map(polynomial,solution["lengths"]))
        f, _ = primitive(polynomial(solution["f"] or [0, 1]))
        assert list(map(str,f)) == row["basisModulus"] and labels[0] == [1]
        # Include zero as an additional label. Each test is ordered by its two indices.
        family = [[]] + labels
        witnesses = []
        for a,b in combinations(family,2):
            h, factor = primitive(minus(b,a))
            key = (f,h)
            if key not in pool:
                u,v = inverse(polynomial(list(h)),polynomial(list(f)))
                pool[key] = (len(pool),dict(F=list(map(str,f)),H=list(map(str,h)),U=list(map(str,u)),V=list(map(str,v))))
            witnesses.append([pool[key][0],str(factor)])
        orbits.append(dict(n=n,pattern=p,orbit=o,labels=len(labels),pairs=witnesses))
        counts=totals.setdefault(n,dict(orbits=0,pairs=0,against_zero=0,among_labels=0))
        counts["orbits"]+=1
        counts["pairs"]+=len(witnesses)
        counts["against_zero"]+=len(labels)
        counts["among_labels"]+=len(witnesses)-len(labels)
    out=dict(source_revision="2291ca086a40cbe91af37edcaaa608d5d0b4cab1",by_sites=totals,unique=len(pool),
             identities=[v for _,v in pool.values()],orbits=orbits)
    (folder/"label-separations.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(json.dumps(dict(unique=len(pool),by_sites=totals)))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    run(parser.parse_args().folder)
