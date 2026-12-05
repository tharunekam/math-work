"""Verify each divisor record, classify known parameter subfamilies, and join both ranges."""
import gzip,json,sys
from collections import Counter
from fractions import Fraction
from math import isqrt,prod
from pathlib import Path
base=Path(__file__).resolve().parent
models={}
for name in sys.argv[1:]:
    for l in (base/name).read_text().splitlines():
        v,b,c,*other=map(int,l.split())
        ds,xs=other[:3],other[3:]
        assert b>1 and c==1+v*b and sum(ds)==2-4*v and prod(ds)==-2*v**3
        assert len(ds)==len(set(ds))==3 and ds==sorted(ds)
        pp=sorted(Fraction(v+d,v) for d in ds)
        assert all(v*s**3+(v-2)*s*s+(1-b)*s+(b+1)==0 for s in pp)
        assert set(xs)=={v-1,*(v*s*s-2*s+1 for s in pp)}
        assert len(set(xs))==4 and min(xs)>0
        marks={}
        for x in xs:
            y2=(1+x)*(1+b*x)*(1+c*x);y=isqrt(y2)
            assert y*y==y2;marks[x]=y
        tag=('Andrasek' if 2 in ds else 'Sadowski' if v in ds else
             's=3' if 2*v in ds else 'other')
        k=(1,b,c)
        assert k not in models
        models[k]=[k,sorted(marks.items()),{'v':v,'d':ds,'family':tag}]
with (base/'split-all.jsonl').open('w') as f:
    for r in models.values():print(json.dumps(r,separators=(',',':')),file=f)
print(json.dumps({'verified_models':len(models),'histogram':Counter(z[2]['family'] for z in models.values())},sort_keys=True))
