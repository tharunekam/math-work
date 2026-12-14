"""Exact dyadic rectangle certificate for weighted mixed-sign factor dominance.
This checks the entire continuous scalar domain via proven interval enclosures,
not a numerical sample. The real-domain soundness theorem is in SquareNormMixed.lean.
"""
from fractions import Fraction as F
import json
L=F(2591,12500);M=F(41209,390625);tc=F(943,1350)

def cover(E,k,w,fuel):
    leaves=[0]*5;depth=0;minmargin=None;cells=0
    def go(r0,r1,lo,hi,f):
        nonlocal depth,minmargin,cells
        cells+=1
        u0=4*r0*r0;u1=4*r1*r1;v0=4*(1-r1)**2
        d0=min(u0*(1-u0),u1*(1-u1));dist=max(0,lo-tc,tc-hi)
        budget=E-L-F(9,20)*dist*dist
        D=F(23,5)-4*r1*(1-r1);C=max(0,v0*w-4*r0-F(8,5))
        B=(v0*(1-k)-hi)*D-C*E;A=(v0-u0)*D
        assert D>=F(18,5) and A>=0
        margins=[-budget,B-A,(1-u1)*B-A*(1-lo+E) if u1<1 else F(0),M*d0*B-A*budget if d0>0 else F(0),u0*B-A*(hi-L) if u0>0 else F(0)]
        # Cross-multiplied leaf test is exactly the divided cap test.
        if budget>=0:
            cap=min(1,(1-lo+E)/(1-u1) if u1<1 else 1,budget/M/d0 if d0>0 else 1,(hi-L)/u0 if u0>0 else 1)
            assert (max(margins)>0)==(v0*(1-k)-(v0-u0)*cap-C*E/D>hi)
        for j,margin in enumerate(margins):
            if margin>0:
                leaves[j]+=1;depth=max(depth,fuel-f)
                minmargin=margin if minmargin is None else min(minmargin,margin)
                return
        assert f>0,(r0,r1,lo,hi)
        r=(r0+r1)/2;t=(lo+hi)/2
        for q in [(r0,r,lo,t),(r0,r,t,hi),(r,r1,lo,t),(r,r1,t,hi)]:go(*q,f-1)
    go(F(0),F(1,2),F(1,2),F(1),fuel)
    return dict(E=str(E),k=str(k),w=str(w),fuel=fuel,leaves=sum(leaves),leaf_types=leaves,depth=depth,cells=cells,min_positive_polynomial_margin=str(minmargin))

out=[cover(F(9,40),F(1,250),F(1),11),cover(F(223,1000),F(3,100),F(1),8),cover(F(11,50),F(13,200),F(1),7)]
print(json.dumps(dict(covers=out,total_leaves=sum(x['leaves'] for x in out),total_cells=sum(x['cells'] for x in out),passed=True),sort_keys=True,indent=2))
