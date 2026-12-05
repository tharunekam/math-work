"""Recover small folded-cover residuals by an exhaustive ambient-field fibre census."""
import sys,json,runpy
from pathlib import Path
from collections import defaultdict
HERE=Path(__file__).resolve().parent
H=runpy.run_path(str(HERE.parent/'fixed-cores-finite/inputs.py'))
V=runpy.run_path(str(HERE.parent/'fixed-cores-finite/verify.py'))
def solve(m,a,b):
    n=2*m;M=2**n-1;d=a*pow(b,-1,M)%M
    low=H['low'](n);p=V['check_mod'](n,low)
    classes=defaultdict(list)
    for x in range(0,M+1,2):
        y=V['power'](x,d,p)^V['power'](x^1,d,p)
        s=classes[y];s.extend([x,x^1])
        if len(s)==6:return dict(m=m,a=a,b=b,low=low,output=y,inputs=s)
    raise RuntimeError((m,a,b,d,max(map(len,classes.values()))))
if __name__=='__main__':
    wanted=set()
    for filename in sys.argv[1:]:
        for row in Path(filename).read_text().splitlines():wanted.add(tuple(map(int,row.split())))
    for m,a,b in sorted(wanted):print(json.dumps(solve(m,a,b),separators=(',',':')),flush=True)
