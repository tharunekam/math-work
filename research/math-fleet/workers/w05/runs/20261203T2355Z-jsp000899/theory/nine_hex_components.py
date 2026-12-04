"""Check 9-site six-distance nested residue blocks built from a regular-hexagon core."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import json
from hexagon_five_extensions import HEX,H,palette,valid,distance
from hexagon_five_budget_five import roots
from extend_finite_five_four import witness

# Vertices of the six edge-midpoint directions, all of squared radius 12.
MID=[(3,1),(0,2),(-3,1),(-3,-1),(0,-2),(3,-1)]
def vthree(a):
    a=F(a);n,d=a.numerator,a.denominator
    v=0
    while n%3==0:v+=1;n//=3
    while d%3==0:v-=1;d//=3
    return v
def sweep(seed):
    old=palette(seed);n=9-len(seed)
    ds=palette(MID);pars={r for a in old for D in ds for r in roots(F(a,D)) if r>0}
    hits=[];cases=Counter()
    for r in sorted(pars):
        candidates=[(r*x,r*y) for x,y in MID]
        for B in combinations(candidates,n):
            if not palette(B)<=old:continue
            P=seed+list(B)
            if not valid(P):continue
            cross={distance(a,b) for a in seed for b in B}
            if len(cross)>3 or cross&old:continue
            cases['palette_and_general_position']+=1
            if max(map(vthree,cross))>=min(map(vthree,old)):continue
            cases['distinct_nested_residue_classes']+=1
            w=witness(P);cases['minimum_W']=min(cases.get('minimum_W',1000),w)
            if w<=21:hits.append({'r':str(r),'B':[[str(x),str(y)] for x,y in B],'W':w})
    return {'sizes':[len(seed),n],'radii_parameters':list(map(str,sorted(pars))),'counts':dict(cases),'survivors':hits}
if __name__=='__main__':
    print(json.dumps([sweep(H),sweep(HEX)],sort_keys=True))
