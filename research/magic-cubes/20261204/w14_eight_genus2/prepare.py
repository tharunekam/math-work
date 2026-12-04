"""Rebuild the atlas strips and compare the 55 previously analyzed offset pairs."""
from pathlib import Path
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import json
import re
import sys
from sympy import factorint

here = Path(__file__).resolve().parent
cube = here.parent
sys.path[:0] = [str(cube / 'root/line_sum'), str(cube / 'root')]
from near_axis import prepare


def offset_key(strip):
    low = [t**3 for t in strip[0]]
    d, e = low[1] - low[0], low[2] - low[0]
    mult = lcm(d.denominator, e.denominator)
    d, e = int(d*mult**3), int(e*mult**3)
    common = 1
    for p, v in factorint(gcd(d,e)).items():
        common *= int(p)**(v//3)
    return (d//common**3, e//common**3)


def sorted_strip(rows):
    positions = sorted(range(3), key=rows[0].__getitem__)
    rows = sorted(tuple(row[i] for i in positions) for row in rows)
    assert len(rows) == 2 and len({row[0] for row in rows}) == 2
    assert len({b**3-a**3 for a,b in zip(*rows)}) == 1
    return rows


def primitive_rows(rows):
    denom = lcm(*(n.denominator for row in rows for n in row))
    scaled = [tuple(int(n*denom) for n in row) for row in rows]
    content = reduce(gcd, (n for row in scaled for n in row))
    return tuple(tuple(n//content for n in row) for row in scaled)


def main():
    source = (cube/'elliptic/genus2_sieve.gp').read_text()
    old = {}
    for line in source.splitlines():
        if not line.startswith('for(i=1,3,slope([['):
            continue
        a,b = re.search(r'slope\(\[\[([^\]]+)\],\[([^\]]+)\]\]',line).groups()
        rows = sorted_strip([[Fraction(x) for x in s.split(',')] for s in (a,b)])
        old[offset_key(rows)] = primitive_rows(rows)
    assert len(old) == 55
    atlas = (cube/'root/line_sum/sum_atlas60000.log').read_text().splitlines()
    strips = []
    for seed, line in enumerate(l for l in atlas if l.startswith('eight ')):
        grid, _ = prepare(line)
        for transpose, mat in enumerate((grid,zip(*grid))):
            rows = sorted_strip([row for row in mat if 0 not in row])
            key = offset_key(rows)
            if key in old:
                assert old[key] == primitive_rows(rows)
            strips.append(dict(seed=seed, transpose=transpose, rows=rows, offsets=key, old=key in old))
    assert len(strips) == 238
    (here/'strips.json').write_text(json.dumps(strips,separators=(',',':'))+'\n')
    count = Counter(tuple(r['offsets']) for r in strips)
    old_count = Counter(tuple(r['offsets']) for r in strips if r['old'])
    print('strips',len(strips),'unique offset pairs',len(count),'old occurrences',sum(old_count.values()),'old offset pairs',len(old_count),'multiplicity',sorted(Counter(count.values()).items()))
    # A strip repeated with two different known points requires a new class check.
    # An old offset already certifies rank >=2, prior to knowing the new pair.
    canonical = {}
    for r in strips:
        key = tuple(r['offsets'])
        pair = primitive_rows(r['rows'])
        if key in canonical:
            assert pair == primitive_rows(canonical[key]['rows'])
        else:
            canonical[key] = r
    (here/'runs.gp').write_text(''.join(f"scan({r['seed']},{r['transpose']},{json.dumps(r['rows'])},{k},5,2003);\n" for r in canonical.values() if not r['old'] for k in range(1,4)))

if __name__ == '__main__':
    main()
