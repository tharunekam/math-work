"""Search finite palettes using ordinarybob's published homogeneous-class rules."""
from itertools import product
from math import comb
import json
from pathlib import Path
def internal(t,mode):
    return (0,int(t>=2),comb(t,2))[mode]
def attach(t,mode):
    return (0,int(t>0),t)[mode]
def cross(x,y,mode):
    return (0,int(x*y>0),x*y)[mode]
def search(remaining):
    by={}
    for c,m in remaining:by.setdefault(c,set()).add(m)
    found={}
    for k in range(2,61):
        for a in range(1,k+1):
            b=k-a
            if b>a:continue
            for ma,ua,mb,ub,h in product(range(3),repeat=5):
                if b==0 and (mb or ub or h):continue
                c=1+internal(a,ma)+attach(a,ua)+internal(b,mb)+attach(b,ub)+cross(a,b,h)
                keys=[m for m in by.get(c,[]) if (c,m) not in found]
                if not keys:continue
                counts={1+internal(i,ma)+attach(i,ua)+internal(j,mb)+attach(j,ub)+cross(i,j,h) for i in range(a+1) for j in range(b+1)}
                for m in keys:
                    if m not in counts: found[c,m]=[a,b,ma,ua,mb,ub,h]
    return found
if __name__=='__main__':
 f=Path(__file__).parent
 left={(r['c'],r['m']) for r in json.loads((f/'finite-secondary.json').read_bytes()) if not(r['triangle'] or r['canonical'])}
 got=search(left)
 print('HOMOGENEOUS',len(got),got,'UNRESOLVED',sorted(left-set(got)))
 (f/'homogeneous-witnesses.json').write_text(json.dumps([{'c':c,'m':m,'witness':w} for (c,m),w in sorted(got.items())],indent=1)+'\n')
