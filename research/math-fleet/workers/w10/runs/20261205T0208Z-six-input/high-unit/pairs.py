"""Enumerate all completions of a small unit-slope mark pair in the high-c interval."""
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
import json,sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'inverse'))
from inverse import coefficients

def solve(b,lo,hi,smax,first):
    rows=[]
    for s in range(2,smax+1):
        for r in range(1,min(first,s-1)+1):
            cs=coefficients(1,b,r,s,lo,hi)
            if cs:rows.append([r,s,cs])
    return dict(b=b,pairs=rows)

if __name__=='__main__':
    bmax,smax,first,lo,hi=map(int,sys.argv[1:6])
    with ProcessPoolExecutor(max_workers=4) as pool,open(sys.argv[6],'w',buffering=1) as out:
        for row in pool.map(partial(solve,lo=lo,hi=hi,smax=smax,first=first),range(2,bmax+1)):
            out.write(json.dumps(row,separators=(',',':'))+'\n')
