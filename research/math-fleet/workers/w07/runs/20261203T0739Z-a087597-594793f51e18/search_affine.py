import argparse
import json
import math
import time
from pathlib import Path

def difference(n):
    s = str(n)
    return int('0' + ''.join(str(abs(int(a)-int(b))) for a,b in zip(s,s[1:])))

def leading_place(n):
    if n == 0:
        return 0
    s = str(n)
    return int(s[0]) * 10 ** (len(s)-1)

def triangular_index(n):
    r = math.isqrt(8*n+1)
    return (r-1)//2 if r*r == 8*n+1 else None

def tri(n):
    return n*(n+1)//2

def search(limit, out):
    started=time.monotonic()
    heads=[]
    for c in range(5,limit+1,5):
        a=2*c*c
        for side,p in [(1,10*difference(a)+a%10),(-1,10*difference(a-1)+9-(a-1)%10)]:
            if p%5:
                continue
            v=math.isqrt(p//5)
            if v>0 and 5*v*v==p:
                heads.append((c,v,side))
    tails=[]
    for b in range(limit+1):
        C=tri(b)
        j=triangular_index(difference(C)+leading_place(C))
        if j is not None:
            tails.append((b,j))
    print(json.dumps({'phase':'filters','limit':limit,'head_count':len(heads),'tail_count':len(tails),'heads':heads,'tails':tails,'seconds':time.monotonic()-started}),flush=True)
    hits=[]
    for c,v,side in heads:
        for b,j in tails:
            shift=b if side==1 else -b-1
            width=max(len(str(2*c*c)),len(str(c*(2*abs(shift)+1))),len(str(tri(shift))))+2
            x=10**width
            m=tri(2*c*x+shift)
            d=difference(m)
            for jout in [j,-j-1]:
                if d!=tri(v*x+jout):
                    continue
                checks=[]
                for e in [width,width+1,width+2,width+5]:
                    xx=10**e
                    n=2*c*xx+shift
                    mm=tri(n)
                    yy=v*xx+jout
                    dd=difference(mm)
                    checks.append({'exponent':e,'index':n,'value':mm,'difference':dd,'output_index':yy,'equal':dd==tri(yy)})
                hit={'c':c,'v':v,'input_shift':shift,'output_shift':jout,'minimum_exponent_tested':width,'checks':checks}
                hits.append(hit)
                print(json.dumps({'phase':'hit',**hit}),flush=True)
    result={'scope':'integer affine triangular indices; finite search and sample checks, not an infinite proof','limit':limit,'heads':heads,'tails':tails,'hits':hits,'seconds':time.monotonic()-started}
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'phase':'finished','hits':len(hits),'seconds':time.monotonic()-started}),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=1000000)
    p.add_argument('--out',type=Path,default=Path('research-a087597/affine-results.json'))
    a=p.parse_args()
    search(a.limit,a.out)
