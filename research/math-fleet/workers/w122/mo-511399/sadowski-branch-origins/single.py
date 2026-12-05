"""Exhaust all normalizations retaining at least one marked source abscissa."""
from pathlib import Path
from math import isqrt,prod
from fractions import Fraction as Q
from collections import Counter
import json,sys
from prepare import sources
sys.path.insert(0,str(sources()))
import all_origins
from replay_edges import factors as certified_factors, certs
all_origins.factors=certified_factors
inspect=all_origins.inspect

def marked(t,s):
    b=12*t+7;c=12*t*t+19*t+8;A=b*c
    roots=tuple(map(Q,(-b,-c,-A)))
    values=(0,t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24))
    assert s*s==33*t*t+46*t+17 and len(set(roots))==3
    pool=set()
    for x in values:
        y=prod(1+a*x for a in (1,b,c))
        assert y>=0 and isqrt(y)**2==y
        z=A*x;pool.add(Q(z))
        for i,e in enumerate(roots):
            if z!=e:pool.add(e+(e-roots[(i+1)%3])*(e-roots[(i+2)%3])/(z-e))
    return roots,pool,values

def run(t,s):
    roots,pool,values=marked(t,s)
    hits={};stats=Counter()
    for v in (1,-1):inspect([v*e for e in roots],{v*z for z in pool},stats,hits)
    return dict(t=t,s=s,marked=values,nonbranch_abscissas=len(pool),stats=stats,models=[[abc,sorted(m.items())] for abc,m in hits.items()])
if __name__=='__main__':
    rows=[run(t,s) for t,s in [(9932,57059),(-4,19),(-689,3954),(-6988,40139)]]
    (Path(__file__).resolve().parent/'single-results.json').write_text(json.dumps(rows,indent=2)+'\n')
    (Path(__file__).resolve().parent/'single-prime-certs.json').write_text(json.dumps(certs,indent=2)+'\n')
    print([(r['t'],len(r['models'])) for r in rows])
