"""Recover *all* pure-repdigit leading slopes and all constant offsets with four fixed clusters."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
from endpoints import adic_endpoint
from quintic_lift import attempt,inverse_cluster


def inverse_constant(diff):
    dd=list(map(int,str(diff))) if diff else []
    out=set()
    for s in range(10):
        states=[(s,0)]
        for delta in dd:
            states=[(y,10*word+y) for x,word in states for y in {x-delta,x+delta} if 0<=y<=9]
        for _,word in states:
            c=F(word)-F(s*10**len(dd),9)
            discriminant=9+72*c
            if discriminant.denominator!=1 or discriminant<0:continue
            t=isqrt(discriminant.numerator)
            if t*t!=discriminant.numerator or not t%2:continue
            out|={(-3+t)//2,(-3-t)//2}
    assert all(adic_endpoint(e,3)==diff for e in out)
    return sorted(out)


def eligible_a(q):
    out=set()
    for norm,s in ((1,5),(2,2),(4,8)):
        cs=inverse_cluster(s,q)
        if 0 in cs:raise ValueError('nonzero leading disturbance required')
        a=norm
        while a<=max(map(abs,cs),default=0):
            if a%2==0 and any(c%a==0 and (c//a)%2==0 for c in cs):out.add(a)
            a*=10
    return sorted(out)


if __name__=='__main__':
    p=Path(__file__).parent
    rows=json.loads((p/'shifted-near-matches.json').read_text())
    data=[]
    for row in rows:
        q=row['ten_D_by_power']
        aa=eligible_a(q[6])
        ee=inverse_constant(q[0]//10)
        records=[]
        for a in aa:
            for e in ee:
                direct=attempt(dict(row,a=a,e=e),True)
                if direct['trials']:records.append(direct)
        trials=[t for r in records for t in r['trials']]
        summary=dict(source=[row[k] for k in ('a','b','d','e')],all_a=aa,all_e=ee,
                     matched_clusters=len(trials),integral_middle=sum('y2' in t for t in trials),
                     identity_count=sum(t['first_failed']=='none' for t in trials))
        print(summary,flush=True)
        data.append(dict(**summary,records=records))
    (p/'quintic-all-endpoints.json').write_text(json.dumps(data,indent=2)+'\n')
