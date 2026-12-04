"""Find every primitive positive integral model based at a point in an input x-pool."""
import argparse,bisect,csv,gzip,json,math
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path


def run(original, points):
    roots0=tuple(F(-1,a) for a in original)
    hist=Counter(); best={}; counts=[]
    for chart in [None,*roots0]:
        if chart is None:
            xs=sorted(points); roots=roots0
        else:
            xs=sorted({1/(x-chart) for x in points if x!=chart} | {F(0)})
            roots=[F(0),*[1/(root-chart) for root in roots0 if root!=chart]]
        low,high=min(roots),max(roots)
        eligible=0
        for q in xs:
            if q>high: sign=1
            elif q<low: sign=-1
            else: continue
            ds=[sign*(q-e) for e in roots]
            delta=F(math.lcm(*(d.numerator for d in ds)),math.gcd(*(d.denominator for d in ds)))
            if sign==1: candidates=xs[bisect.bisect_left(xs,q+delta):]
            else: candidates=xs[:bisect.bisect_right(xs,q-delta)]
            positive=[]
            for z in candidates:
                x=sign*(z-q)/delta
                if x.denominator==1:positive.append(x.numerator)
            n=len(positive);hist[n]+=1;eligible+=1
            if n<3:continue
            a=tuple(sorted(int(delta/d) for d in ds))
            witnesses=tuple(sorted(positive))
            assert all(x>0 and math.isqrt(v:=math.prod(ai*x+1 for ai in a))**2==v for x in witnesses)
            if len(best.get(a,()))<n:best[a]=witnesses
        counts.append([str(chart),eligible])
    return {'seed_triple':original,'x_pool':len(points),'chart_basepoints':counts,'histogram':dict(hist),
            'best_models':[{'a':a,'x':w} for a,w in sorted(best.items(),key=lambda t:-len(t[1]))[:50]]}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
    s=defaultdict(set)
    with gzip.open(a.input,'rt') as f:
        for row in csv.DictReader(f,delimiter='\t'):
            s[tuple(int(row[k]) for k in ('a','b','c'))].add(F(int(row['x_numerator']),int(row['x_denominator'])))
    report=[run(seed,xs) for seed,xs in s.items()]
    a.output.write_text(json.dumps(report,indent=2)+'\n')
    for row in report:print(row['seed_triple'],row['x_pool'],row['histogram'],[(s['a'],len(s['x'])) for s in row['best_models'][:6]])
