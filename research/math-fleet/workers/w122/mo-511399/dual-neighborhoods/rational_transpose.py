"""All primitive rationally shifted transpositions retaining two or more marked source rows."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json
import sys
from sympy import divisors


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def normalize(abc, marks):
    marks = sorted(marks)
    # Supply all denominators for q+a*p = gcd(q,a)*d.
    options = {}
    for a in abc:
        common = gcd(*(1+a*x for x in marks))
        options[a] = list(map(int, divisors(a*common)))
    origins = set()
    for a,b in combinations(abc,2):
        for u in options[a]:
            for v in options[b]:
                p,remainder = divmod(v-u,b-a)
                if remainder:
                    continue
                q = u-a*p
                if q > 0 and gcd(p,q) == 1 and p < q*marks[0]:
                    origins.add((p,q))
    for p,q in sorted(origins):
        differences = [q*x-p for x in marks]
        D = gcd(*differences)
        target = tuple(value//D for value in differences)
        hits = []
        for a in abc:
            denominator = q+a*p
            if denominator <= 0:
                continue
            n,remainder = divmod(a*D,denominator)
            if remainder or n <= 0:
                continue
            if square(q*denominator*prod(1+a*x for x in marks)):
                assert square(prod(1+c*n for c in target))
                hits.append(n)
        if len(hits) >= 2:
            yield (p,q),target,hits


def main():
    source = json.loads(Path(sys.argv[1]).read_text())
    outputs = {}
    total = charts = 0
    witness = {}
    for abc,marks in source:
        for triple in combinations(sorted(set(marks)),3):
            total += 1
            for origin,target,hits in normalize(abc,triple):
                charts += 1
                union = outputs.setdefault(target,set())
                if not union or len(hits)>len(witness[target][3]):
                    witness[target] = [abc,triple,list(origin),hits]
                union.update(hits)
    rows = [[target,sorted(hits),witness[target]] for target,hits in sorted(outputs.items())]
    print(json.dumps(dict(models=len(source),triples=total,charts=charts,targets=len(rows),
                          multiplicity=dict(Counter(len(h)for h in outputs.values())))), file=sys.stderr)
    for row in rows:
        print(json.dumps(row,separators=(',',':')))


if __name__ == '__main__':
    main()
