"""Verify integer representatives of the two moving examples from their recorded labels."""
from fractions import Fraction
from math import isqrt,lcm
from pathlib import Path
import json


def check(example):
    A=list(map(Fraction,example['row_labels']))
    B=list(map(Fraction,example['column_labels']))
    d=lcm(*(v.denominator for v in A+B))
    aa=[int(d*d*x) for x in A]
    bb=[int(d*d*x) for x in B]
    assert len(set(aa))==len(set(bb))==5
    assert min(aa)>=0 and min(bb)>0
    roots=[[isqrt(a+b) for b in bb] for a in aa]
    flags=[[roots[i][j]**2==a+b for j,b in enumerate(bb)] for i,a in enumerate(aa)]
    assert flags==example['square_cells']
    assert flags==[[i<3 or j<3 for j in range(5)] for i in range(5)]
    assert (B[2]-B[0])/(B[1]-B[0])==Fraction(example['normalized_first_three_columns'])
    return {'t':example['t'],'square_scaling_factor':str(d*d),'integer_rows':list(map(str,aa)),
            'integer_columns':list(map(str,bb)),'integer_floor_roots':[[str(r) for r in rs] for rs in roots],
            'square_sum_count':sum(map(sum,flags))}


if __name__=='__main__':
    records=json.loads(Path(__file__).with_name('family-examples.json').read_text())
    print(json.dumps([check(row) for row in records],indent=2))
