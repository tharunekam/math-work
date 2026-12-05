"""Exact sign-chart exclusion when all three positive slopes exceed the tested bound."""
from fractions import Fraction as Q
from functools import reduce
from pathlib import Path
import json,sys
import sympy as sp
from hunt import mul,evaluate
from math import gcd

def inequalities(f,M):
    F=reduce(mul,([1,a] for a in f['abc']),[1])
    h2=mul(f['h'],f['h'])+[0]
    B=[[u,2*v,w] for u,v,w in zip(F,f['H'],h2)]
    q=B.copy()
    for j,c in enumerate([1,3,3]):q.append([c*a-M**(3-j)*b for a,b in zip(B[3],B[j])])
    return [tuple(a//(reduce(gcd,row) or 1) for a in row) for row in q]
def cells(f,M):
    q=inequalities(f,M)
    if any(not any(p) for p in q):return dict(form=f['index'],constant_impossible=True,open_cells=0,feasible=[])
    t=sp.Symbol('s')
    polys=[sp.Poly(sum(int(v)*t**j for j,v in enumerate(p)),t) for p in q if any(p[1:])]
    roots=sp.polys.polytools.intervals(polys,strict=True,fast=True)
    intervals=[(Q(int(l.p),int(l.q)),Q(int(r.p),int(r.q))) for (l,r),_ in roots]
    assert all(r<l for (_,r),(l,_) in zip(intervals,intervals[1:]))
    samples=[intervals[0][0]-1]+[(r+l)/2 for (_,r),(l,_) in zip(intervals,intervals[1:])]+[intervals[-1][1]+1] if intervals else [Q(0)]
    sign=[[int(evaluate(p,s)>0) for p in q] for s in samples]
    return dict(form=f['index'],open_cells=len(samples),intervals=[[str(l),str(r)] for l,r in intervals],
                first_nonpositive_per_cell=[next((i for i,v in enumerate(row) if not v),None) for row in sign],
                feasible=[str(s) for s,row in zip(samples,sign) if all(row)])
if __name__=='__main__':
    out=Path(__file__).resolve().parent;M=10000
    forms=[json.loads(s) for s in (out/'forms.jsonl').read_text().splitlines()]
    rows=[cells(f,M) for f in forms]
    (out/'large-cells.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows))
    print('cells',sum(r['open_cells'] for r in rows),'feasible',[(r['form'],len(r['feasible'])) for r in rows if r['feasible']])
