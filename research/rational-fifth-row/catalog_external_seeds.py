"""Normalize selected publicly documented four-by-five rectangles for the cycle solver."""
import argparse
import json
import math
import re
from fractions import Fraction as F
from pathlib import Path

from transpose_search import pair, rational_square


def sqrt_fraction(x):
    x = F(x)
    assert rational_square(x)
    return F(math.isqrt(x.numerator), math.isqrt(x.denominator))


def normalize(columns, offsets, origin):
    candidates = []
    cols = sorted(map(F, columns))
    for anchor in offsets:
        roots = [sqrt_fraction(c+anchor) for c in cols]
        den = math.lcm(*(r.denominator for r in roots))
        nums = [int(r*den) for r in roots]
        common = math.gcd(*nums)
        primitive = tuple(r//common for r in nums)
        scale = F(den,common)**2
        new_offsets = sorted(scale*(y-anchor) for y in offsets)
        marks = [sqrt_fraction(primitive[0]**2+y) for y in new_offsets]
        candidates.append((primitive[-1], primitive, anchor, scale, marks))
    _, roots, anchor, scale, marks = min(candidates)
    meta = dict(origin, anchor=str(anchor), square_scale=pair(scale),
                original_five_labels=[str(x) for x in cols], original_four_offsets=[str(x) for x in offsets])
    assert all(rational_square(F(z*z + u*u - roots[0]**2)) for z in roots for u in marks)
    return [[str(x) for x in marks], list(roots), meta]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--catalog',type=Path,required=True)
    ap.add_argument('--literature',type=Path,required=True)
    ap.add_argument('--egense',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    records=[]
    pattern=r'^\s*(\d+) ([0-9,]+) \| ([0-9,]+) \| ([1-5]),([1-5])\s*$'
    for m in re.finditer(pattern,args.catalog.read_text(),re.M):
        table=int(m[1])
        if table not in (43,45):continue
        aa,bb=list(map(int,m[2].split(','))),list(map(int,m[3].split(',')))
        for side,cols,rows,omit in [('A',aa,bb,int(m[5])-1),('B',bb,aa,int(m[4])-1)]:
            keep=[v for i,v in enumerate(rows) if i!=omit]
            records.append(normalize(cols,keep,dict(source='@xiaochuansun114514-sudo, 55-table 24-of-25 catalogue, data 2/3, 2026-12-03',
                          public_url='https://lefttosolve.com/p/mse-3099983/agent.txt',catalog_table=table,
                          fixed_five_side=side, omitted_opposite_index_zero_based=omit)))
    known,roots,provenance = json.loads(args.literature.read_text())[2]
    cols=[x*x for x in roots]
    base_rows=[F(x)**2-cols[0] for x in known]
    for n,d,hits in json.loads(args.egense.read_text())['additional_rows']:
        ys=sorted(base_rows+[F(n,d)])
        records.append(normalize(ys,[F(cols[i]) for i in hits],
                          dict(source='Transpose from the signed four-cycle extension of the Thomas Egense published 4-by-5 example',
                               public_url=provenance['source_url'], original_new_offset=[n,d], original_hits=hits,
                               original_scale_divisor=provenance['root_scale_divisor'])))
    assert len(records)==5
    args.output.write_text(json.dumps(records,indent=2)+'\n')
    for i,(marks,roots,meta) in enumerate(records,1):print(i,meta.get('catalog_table','Egense'),meta.get('fixed_five_side',''),roots,marks)
if __name__=='__main__':main()
