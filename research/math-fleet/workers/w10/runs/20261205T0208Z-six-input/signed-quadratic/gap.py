"""Certified lower-slope bounds for a quadratic-net ordinate hyperplane."""
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,sys
out=Path(__file__).resolve().parent
P=1<<256
def roots(nums):
    v=[]
    for z in nums:
        n=z*P*P;s=isqrt(n);v.append((s,s+int(s*s!=n)))
    return v
def gap(xs,wts,eps,r,magnitude):
    lo=sum(w*e*x*r0[w*e<0] for x,w,e,r0 in zip(xs,wts,eps,r));hi=sum(w*e*x*r0[w*e>=0] for x,w,e,r0 in zip(xs,wts,eps,r))
    assert lo<=hi
    l=max(0,lo,-hi)
    return (magnitude//l if l else None)
def build(f,src):
    X=f['xs'];h0,h1=f['h'];W=[Q(h0+h1*x,prod(x-z for z in X if x!=z)) for x in X];d=lcm(*(v.denominator for v in W));W=[int(d*v) for v in W];g=reduce(gcd,W);W=[v//g for v in W]
    assert sum(a*b for a,b in zip(W,f['ys']))==0 and all(sum(a*x**k for a,x in zip(W,X))==0 for k in range(3))
    sq=roots(X);m=2*sum(abs(a)*r[1] for a,r in zip(W,sq));rows=[]
    for j in range(16):
        eps=[-1 if i and j>>(i-1)&1 else 1 for i in range(5)]
        rows.append(gap(X,W,eps,sq,m))
    return dict(form=f['index'],weights=W,bounds=rows)
if __name__=='__main__':
    forms=[json.loads(l) for l in (out.parent/'signed-interpolation/forms.jsonl').read_text().splitlines()]
    rows=[build(f,None) for f in forms]
    aa=[k for r in rows for k in r['bounds'] if k is not None]
    print('zero',len(rows)*16-len(aa),'positive',sum(k>0 for k in aa),'max',max(aa),'sum',sum(aa),'quantiles',sorted(aa)[::300])
    (out/'first-gap.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
