"""Produce and verify rational polynomial identities for all irrational-orbit codes.

Run with --json to write one deterministic JSON record per extension code.
Each polynomial is a list of [x exponent, y exponent, numerator, denominator].
"""
import argparse
import hashlib
import json
from itertools import product

from sympy import QQ, sqrt
from sympy.polys.rings import ring


def equations(one, x, y, mask, code):
    lengths = (one, x, y)
    a, b, d, c, e, f = [lengths[int(bit)] for bit in mask]
    d0, d1, d2, d3 = [lengths[i] for i in code]
    s = a+b-c
    det = 4*a*b-s*s
    def residual(p,q,l):
        return b*p**2 - s*p*q + a*q**2 - det*l
    p, q = d0+a-d1, d0+b-d2
    return residual(p,q,d0), residual(p-(d+a-e),q-(d+b-f),d3)


def orbit_records(mask, value, linear_coefficient):
    field = QQ.algebraic_field(value)
    univariate, Y = ring("Y", field)
    # The generator of this field is the squared ratio itself.
    x_value = univariate(field.unit)
    bivariate, x, y = ring("x,y", QQ)
    relation = x*x - linear_coefficient*x + 1
    def lift(polynomial):
        terms = {}
        for (dy,), coefficient in polynomial.items():
            for dx, rational in enumerate(reversed(coefficient.to_list())):
                if rational:
                    terms[(dx,dy)] = rational
        return bivariate.from_dict(terms)
    def serialize(poly):
        return [[i,j,int(q.numerator),int(q.denominator)]
                for (i,j),q in sorted(poly.items())]
    for code in product(range(3),repeat=4):
        f, g = equations(bivariate.one,x,y,mask,code)
        ff, gg = equations(univariate.one,x_value,Y,mask,code)
        base = dict(mask=mask,code="".join(map(str,code)),m=linear_coefficient)
        if not ff and not gg:
            fp, gp = f.exquo(relation), g.exquo(relation)
            assert f == relation*fp and g == relation*gp
            yield dict(base,kind="free",f_quotient=serialize(fp),g_quotient=serialize(gp))
            continue
        u, v, h = map(lift,ff.gcdex(gg))
        quotient = (u*f + v*g - h).exquo(relation)
        assert u*f + v*g == h + quotient*relation
        yield dict(base,kind="bezout",u=serialize(u),v=serialize(v),
                   h=serialize(h),quotient=serialize(quotient))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json",action="store_true")
    args = parser.parse_args()
    cases = [("000011",2+sqrt(3),4),("001111",2+sqrt(3),4),
             ("001101",(3+sqrt(5))/2,3)]
    digest = hashlib.sha256()
    for mask,value,m in cases:
        records = list(orbit_records(mask,value,m))
        assert len(records) == 81
        for record in records:
            line = json.dumps(record,sort_keys=True,separators=(",",":"))
            digest.update((line+"\n").encode("ascii"))
            if args.json:
                print(line)
        if not args.json:
            free = [r["code"] for r in records if r["kind"]=="free"]
            print(f"{mask}: 81 checked rational identities, free codes {free}")
    if not args.json:
        print("SHA256 of canonical JSONL:",digest.hexdigest())


if __name__ == "__main__":
    main()
