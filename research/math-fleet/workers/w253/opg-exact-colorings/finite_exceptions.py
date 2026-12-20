"""Resolve finite exceptions using the signed parent's exact arithmetic condition."""
from boundary_arithmetic import find
from pathlib import Path
import json
from math import isqrt

def fixed_interval(a,r,i,common):
    if common: return ((1,1) if i else (0,0))
    return max(0,i+r-a),min(i,r)
def hits(a,b,r,s,qa,qb,m):
    w=m-1
    for i in range(a+1):
        lo,hi=fixed_interval(a,r,i,qa)
        lower=max(0,(w-r-s+i-1)//i) if i else 0
        upper=min(b,w//i) if i else b
        if i==0 and w>r+s:continue
        for j in range(lower,upper+1):
            bot,top=fixed_interval(b,s,j,qb)
            if i*j+lo+bot<=w<=i*j+hi+top:return True
    return False
def canonical(c,m):
    for cap in (0,1,4,12,35,100,c):
        for a in range(1,isqrt(c-1)+1):
            for b in range(max(a,1,(c-1-cap+a-1)//a),1+(c-1)//a):
                rest=c-1-a*b
                for r in range(max(0,rest-b),min(a,rest)+1):
                    s=rest-r
                    for qa in ([True,False] if r==1 else [False]):
                        for qb in ([True,False] if s==1 else [False]):
                            if not hits(a,b,r,s,qa,qb,m): return [a,b,r,s,qa,qb]
    return None
def main():
    folder=Path(__file__).parent
    inp=json.loads((folder/'finite-arithmetic-search.json').read_bytes())
    result=[]
    for p,gap,c,m in inp['failures']:
        tri=next((x for a in range(3,min(65,c)) if (x:=find(c,m,a))),None)
        rect=None if tri else canonical(c,m)
        result.append({'c':c,'m':m,'triangle':tri,'canonical':rect})
    (folder/'finite-secondary.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    remaining=[(r['c'],r['m']) for r in result if not r['triangle'] and not r['canonical']]
    print('triangle',sum(bool(r['triangle']) for r in result),'canonical',sum(bool(r['canonical']) for r in result),'unresolved',remaining,flush=True)
if __name__=='__main__':main()
