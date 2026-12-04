from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algebra'))
from highrank_four import get_data,generators,group
from fractions import Fraction
for D,G in get_data().items():
    pts=group(D,generators(D,G),int(sys.argv[1]))
    L={-min(a,b) for a,b,coeff in pts.values() if a*b<0}
    for l in L:
        assert l>0
    print(D,0,len(L),*(v for x in sorted(L) for v in (x.numerator,x.denominator)),flush=True)
