from fractions import Fraction
from pathlib import Path
import json
here=Path(__file__).resolve().parent
witnesses={}
for f in sorted(here.glob('path-*.txt')):
    data=list(map(int,f.read_text().split()))
    if not data: continue
    n,denominator,nodes,leaves,*path=data
    assert sorted(path)==list(range(1,n+1))
    assert (path[0],path[-1])==(n-1,n)
    differences=[a*a-b*b for a,b in zip(path,path[1:])]
    assert all(denominator%d==0 for d in differences)
    assert sum(denominator//d for d in differences)==0
    assert sum(Fraction(1,d) for d in differences)==0
    witnesses[n]={'path':path,'denominator':denominator}
(here/'verified.json').write_text(json.dumps(dict(sorted(witnesses.items())),indent=1)+'\n')
print('Verified endpoint witnesses',sorted(witnesses))
