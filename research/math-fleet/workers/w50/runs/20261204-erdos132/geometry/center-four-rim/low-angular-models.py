"""Canonical four-rim phase models on the low-palette angular strata."""
from fractions import Fraction as F
from functools import reduce
from math import gcd,lcm
from pathlib import Path
import json,runpy
src=runpy.run_path(str(Path(__file__).with_name('angular-rank-census.py')))
def canon(R,d):
    pin=[src['char'](R,q) for q in src['P']]
    if not d:
        vals=[F(row[3])%1 for row in pin]
        best=min(tuple(sorted((s*(x-v))%1 for x in vals)) for s in (1,-1) for v in vals)
        n=lcm(*(v.denominator for v in best))
        return (n,tuple((0,int(v*n)) for v in best))
    j=next(i for i in range(3) if any(row[i] for row in pin))
    slopes=[F(row[j]) for row in pin];offset=[F(row[3])%1 for row in pin]
    m=lcm(*(a.denominator for a in slopes));a=[int(v*m) for v in slopes]
    g=reduce(gcd,[v-a[0] for v in a]);a=[(v-a[0])//g for v in a]
    choices=[]
    for i in range(4):
        for j in range(4):
            diff=a[j]-a[i]
            if not diff:continue
            for u in range(abs(diff)):
                twist=(offset[i]-offset[j]+u)/diff
                for sign in (1,-1):
                    for conj in (1,-1):
                        choices.append(tuple(sorted((sign*(v-a[i]),conj*(b-offset[i]+(v-a[i])*twist)%1) for v,b in zip(a,offset))))
    best=min(choices)
    n=lcm(*(v.denominator for a,v in best))
    return n,tuple((a,int(v*n)) for a,v in best)
def run():
    allmodels={}
    def record(R,d,n):
        if (d,n) not in ((1,4),(0,3)):return
        key=(d,n,*canon(R,d));allmodels[key]=allmodels.get(key,0)+1
    src['census'](record)
    return [dict(dimension=d,palette=n,torsion=h,pins=P,flats=v) for (d,n,h,P),v in sorted(allmodels.items())]
if __name__=='__main__':print(json.dumps(run(),separators=(',',':')))
