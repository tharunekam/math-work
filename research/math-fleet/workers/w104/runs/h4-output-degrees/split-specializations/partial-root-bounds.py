"""Find universal asymptotic lower bounds after bounding the constants of the splitting field."""
import argparse,json,runpy
from collections import Counter
from math import gcd,lcm
from pathlib import Path
ROOT=Path(__file__).resolve().parent
S=runpy.run_path(str(ROOT/'split-constants.py'))
def get(d,hs):
    C=S['bounds'](d,hs)
    G=C['bound'];best=0;witness=None
    if 2%G==0:
        C['even_lower']=d-1
        return C
    D=S['derivative_poly'](d)
    for h in hs:
        e=h.bit_length()-1
        if 2%gcd(e,G):continue
        W=S['compose'](h,D)
        if S['pgcd'](W,S['deriv'](W))!=1:continue
        degs=S['ddf'](W)
        assert all(i%e==0 for i in degs) and sum(degs)==(d-1)*e
        selected=[i for i in degs if 2%gcd(i,G)==0]
        k=sum(selected)//e
        if k>best:
            best=k
            witness=dict(h=hex(h),degree=e,selected=dict(sorted(Counter(selected).items())),extension=lcm(*selected),lower=k)
        if best==d-1:break
    C.update(even_lower=best,partial=witness)
    return C
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--max',type=int,default=127);a.add_argument('--h-degree',type=int,default=5)
    args=a.parse_args();hs=list(S['inputs'](args.h_degree));rows=[]
    for d in range(7,args.max+1,2):
        if d%3==0:continue
        r=get(d,hs);rows.append(r)
        print(d,r['bound'],r['even_lower'],flush=True)
    (ROOT/f'partial-root-bounds-{args.max}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
