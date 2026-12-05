"""Generate the small half-field cases not covered by the rational triple curve."""
from math import gcd
from pathlib import Path
import runpy,json,sys
HERE=Path(__file__).resolve().parent
helpers=runpy.run_path(str(HERE.parent/'fixed-cores-finite/inputs.py'))
search=runpy.run_path(str(HERE/'search.py'))
S=runpy.run_path(sys.argv[1])
rows=json.loads(Path(sys.argv[2]).read_text())
for r in rows:
    if r['count']<3:continue
    a,b=r['a'],r['b'];u,v=search['polys'](a,b,S);K=r['degree'];L=K-1
    threshold=(2*(1+L*L*(2*L-3))+12)**2
    for m in range(6,threshold.bit_length()):
        if 2**m>=threshold:continue
        n=2*m; order=2**n-1
        if gcd(a*b,order)!=1:continue
        d=a*pow(b,-1,order)%order
        if d in helpers['standard'](n):continue
        print(m,a,b,helpers['low'](m),hex(u)[2:],hex(v)[2:])
