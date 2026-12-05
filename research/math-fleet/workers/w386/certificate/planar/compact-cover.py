"""Reconstruct and verify seven small integer examples from one fixed point set."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path
import json

here=Path(__file__).resolve().parent
audit=run_path(str(here/'convex-check.py'))
cover=run_path(str(here/'catalog-cover.py'))
y=[0,436,404,373,343,207,182,154,125,140,112,82,61,29,1]

def new_slope(order,h):
    lower,upper=[],[]
    for i,j in zip(order,order[1:]):
        boundary=Fraction(y[i]-y[j],j-i)
        (lower if h*(j-i)>0 else upper).append(boundary)
    for b in range(1,10000):
        lo=max((s*b).__floor__()+1 for s in lower) if lower else -10**12
        hi=min((s*b).__ceil__()-1 for s in upper) if upper else 10**12
        if lo<=hi:
            return Fraction(min(max(0,lo),hi),b)
    raise ValueError('no small rational projection')

def main():
    src=json.loads((here/'catalog-cover.json').read_text())
    old=src['single_seed_y']
    base=list(enumerate(y))
    assert not audit['check_geometry'](base)['hull_size_for_six']['6']
    info=[]
    all_cases=set()
    for row in src['projections']:
        h,v=row['h'],row['v']
        order=sorted(range(15),key=lambda i:h*(row['A']*i+row['B']*old[i]))
        s=new_slope(order,h)
        A,B=s.numerator,s.denominator
        pts=[(h*(A*i+B*y[i]),-v*i) for i in order]
        stats=audit['check_geometry'](pts)
        assert stats['hull_size_for_six']['6']==0
        turns={t:audit['area'](*(pts[i] for i in t))>0 for t in sorted(combinations(range(15),3),key=lambda t:t[::-1])}
        cup,cap=cover['longest'](turns)
        assert cup<=4 and cap==5
        word=sum(1<<i for i in range(13) if turns[i,i+1,i+2])
        assert word==row['word']
        mask=cover['mask_for_word'](word)
        cases=[key for i,key in enumerate(cover['ids']) if mask & (1<<i)]
        assert cases==list(map(tuple,row['cases']))
        all_cases.update(cases)
        info.append(dict(A=A,B=B,h=h,v=v,word=word,cases=cases,x=[p[0] for p in pts],y=[p[1] for p in pts]))
    assert len(all_cases)==48
    out=dict(seed_x=list(range(15)),seed_y=y,coordinate_rule=src['coordinate_rule'],projections=info)
    (here/'compact-cover.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(r['A'],r['B'],r['h'],r['v']) for r in info])

if __name__=='__main__':
    main()
