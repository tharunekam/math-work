"""Check the affine identifications, square entries and closure of a transposition receipt."""
import argparse
import json
import math
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path


def sq(x):
    x=F(x)
    return x>=0 and math.isqrt(x.numerator)**2==x.numerator and math.isqrt(x.denominator)**2==x.denominator


def load(path):
    return json.loads(path.read_text())


def main():
    here=Path(__file__).resolve().parent
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--seeds',type=Path,default=here/'seeds.json')
    cli.add_argument('--initial',type=Path,default=here/'split-result.json')
    cli.add_argument('--receipt',type=Path,required=True)
    opts=cli.parse_args()
    seeds,data,initial=map(load,(opts.seeds,opts.receipt,opts.initial))
    grids={}
    for a,b,_ in seeds:
        for omit in range(6):
            keep=[r for j,r in enumerate(b) if j!=omit]
            g=math.gcd(*keep)
            grids[len(grids)]=([F(r*r,g*g) for r in keep],
                               {F(r*r-b[0]**2,g*g) for r in a})
    assert len(grids)==data['original_five_column_shapes']==data['original_five_column_inputs']==426
    for entry in data['grids']:
        key=entry['id']
        vals=([F(r*r) for r in entry['compact_roots']],{F(*y) for y in entry['known_rows']})
        if key in grids:assert vals==grids[key]
        grids[key]=vals
    look=defaultdict(list)
    for gid,(cols,known) in sorted(grids.items()):
        assert len(cols)==5 and cols==sorted(set(cols))
        assert len(known)==4 and all(sq(c+y) for c in cols for y in known)
        d=cols[-1]-cols[0]
        ratios=tuple((c-cols[0])/d for c in cols)
        assert all(not sq(d/prev) for prev in look[ratios]),gid
        look[ratios].append(d)

    links=0
    def check_link(rows,cols,extra,hits,target):
        nonlocal links
        assert extra not in rows
        actual=[j for j,c in enumerate(cols) if sq(extra+c)]
        assert hits==actual and len(hits)==4
        # Express the target labels directly as C'=alpha*R+beta.
        new,known=grids[target]
        fixed=sorted(rows|{extra})
        scale=(new[-1]-new[0])/(fixed[-1]-fixed[0])
        translate=new[0]-scale*fixed[0]
        assert sq(scale) and new==[scale*x+translate for x in fixed]
        assert known=={scale*cols[j]-translate for j in hits}
        links+=1

    assert len(data['initial_grid_ids'])==len(initial['additional_four_or_more'])
    for (i,n,d,hits),target in zip(initial['additional_four_or_more'],data['initial_grid_ids'],strict=True):
        a,b,_=seeds[i-1]
        check_link({F(r*r-b[0]**2) for r in a},[F(z*z) for z in b],F(n,d),hits,target)
    seen=set()
    for stage in data['stages']:
        active=set(stage['fresh_grid_ids'])
        assert not (seen&active)
        seen|=active
        generated=stage['generated_links']
        assert len(generated)==len(stage['four_or_more'])
        for (gid,n,d,hits),(g,n1,d1,target) in zip(stage['four_or_more'],generated,strict=True):
            assert gid==g and n==n1 and d==d1 and gid in active
            cols,rows=grids[gid]
            check_link(rows,cols,F(n,d),hits,target)
    assert not data['witnesses'] and not data['unscreened_grid_ids']
    assert seen==set(grids)-set(range(426))
    print(f'{len(grids)} distinct affine-square classes; {len(seen)} new grids; '
          f'{links} verified transpositions; all 20 known cells per grid checked.')


if __name__=='__main__':
    main()
