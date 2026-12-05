"""Check every primitive identity and bind each normalized difference to its original squared-length labels."""
import argparse
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from sympy import Poly, QQ, Rational, Symbol

x = Symbol("x")


def poly(raw):
    seq = raw if isinstance(raw, list) else [raw]
    return Poly.from_list([Rational(v) for v in reversed(seq)], x, domain=QQ)


def verify(folder):
    bundle = json.loads((folder/"label-separations.json").read_text())
    frames = json.loads((folder/"gram-orbits.json").read_text())
    nine = json.loads((folder/"solutions9.json").read_text())["by_pattern"]
    ten = json.loads((folder/"solutions10.json").read_text())
    identities = []
    for row in bundle["identities"]:
        f,h,u,v = [poly(row[k]) for k in ("F","H","U","V")]
        assert u*h + v*f == poly([1])
        identities.append((f.monic(),h))
    assert len(identities) == len(set(identities)) == bundle["unique"]
    used, total = set(), 0
    for original, cert in zip(frames, bundle["orbits"], strict=True):
        n,p,o=[cert[k] for k in ("n","pattern","orbit")]
        assert [n,p,o] == [original[k] for k in ("n","pattern","orbit")]
        row = nine[p]["solutions"][o] if n == 9 else ten[p][o]
        f = poly(row["f"] or [0,1]).monic()
        labels = [poly([0])] + list(map(poly, row["lengths"]))
        assert labels[1] == poly([1]) and len(labels) == cert["labels"]+1
        for (a,b),(idx,mult) in zip(combinations(labels,2),cert["pairs"],strict=True):
            g,h = identities[idx]
            assert g == f and Fraction(mult) != 0 and b-a == h.mul_ground(Rational(mult))
            used.add(idx)
            total+=1
    assert len(used) == len(identities)
    print(f"Verified {len(identities)} polynomial identities and {total} exact distance differences in {len(frames)} orbits")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    verify(parser.parse_args().folder)
