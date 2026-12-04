#!/usr/bin/env python3
"""Produce sparse rational dual witnesses for each small affine ruler chamber."""
from fractions import Fraction
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
import json

import numpy as np
from scipy.optimize import linprog

from search_bose_order_chambers import candidates, distance_order


def produce(q):
    base,crop,count,cases = candidates(q)
    entries=[]
    worst=None
    for g,u,t in cases:
        e=distance_order(g)
        intervals=np.zeros((len(e),q-1),dtype=int)
        for a,(i,j) in zip(intervals,e):
            a[i:j]=1
        rows=np.vstack((intervals[:1],np.diff(intervals,axis=0)))
        res=linprog(np.ones(q-1),A_ub=-rows,b_ub=-np.ones(len(rows)),bounds=(None,None),method='highs')
        assert res.success
        weights=[Fraction(max(0,-v)).limit_denominator(100000) for v in res.ineqlin.marginals]
        coef=[sum((weights[j]*int(rows[j,i]) for j in range(len(rows))), Fraction())
              for i in range(q-1)]
        if not all(x==1 for x in coef):
            # Preserve rigor even if rational reconstruction missed a pivot.
            # Nonnegative objective residuals can use the known lower bound g_i>=1.
            den=10**7
            w=[max(0,round(-float(v)*den)) for v in res.ineqlin.marginals]
            den=max([den]+[sum(w[j]*int(rows[j,i]) for j in range(len(w))) for i in range(q-1)])
            weights=[Fraction(x,den) for x in w]
            coef=[sum((weights[j]*int(rows[j,i]) for j in range(len(rows))), Fraction())
                  for i in range(q-1)]
        assert all(v<=1 for v in coef)
        value=sum(weights)+sum(1-v for v in coef)
        worst=value if worst is None else min(value,worst)
        den=lcm(*(x.denominator for x in weights))
        sparse=[[i+1,int(x*den)] for i,x in enumerate(weights) if x]
        entries.append([u,t,den,sparse])
    return dict(q=q,parent=base,exact_affine_crop_span=crop,
                minimum_dual_bound=[worst.numerator,worst.denominator],entries=entries)


if __name__=='__main__':
    out=[]
    target=Path(__file__).with_name('bose-chamber-duals.json')
    for q in (5,7,8,9,11,13,16):
        r=produce(q)
        out.append(r)
        print(q,r['minimum_dual_bound'],len(r['entries']),flush=True)
    target.write_text(json.dumps(out,separators=(',',':'))+'\n')
