"""Third-slope necessary enclosure from signed Taylor terms, followed by exact square tests."""
from math import isqrt,lcm,prod
from fractions import Fraction as Q
from pathlib import Path
import json,gzip,sys
from gap import out,roots
def ceilq(a,b):return -(-a//b)
def signed(weights,sums):
    l=sum(w*t for w,t in zip(weights,sums))
    return l+sum(w for w in weights if w<0),l+sum(w for w in weights if w>0)
def exact_zero(w,rr):
    classes={}
    for v,n in zip(w,rr):
        for r in classes:
            t=isqrt(r*n)
            if t*t==r*n:
                classes[r]+=Q(v*t,r);break
        else:classes[n]=Q(v)
    return all(v==0 for v in classes.values())
src=json.loads((out/'first-gap.json').read_text());blocks=json.loads((out/'refined.json').read_text())
fs=[json.loads(l) for l in (out.parent/'signed-interpolation/forms.jsonl').read_text().splitlines()]
counts=dict(ab_pairs=0,c_ranges=0,c_candidates=0,max_c=0);exc=[];hits=[];widen=[];large=[];reg={}
# Extra trials wider than 20000 values, if any, get exact polynomial solving separately.
MAX_RANGE=20000
with gzip.open(out/'third-ranges.jsonl.gz','wt',compresslevel=7) as dest:
 for i,k,j,a,low,high in blocks:
    f=fs[16*i+k];X=f['xs'];ww=src[16*i+k]['weights'];w=[n*(-1 if m and j>>(m-1)&1 else 1) for m,n in enumerate(ww)]
    d=lcm(*(x*x for x in X));Sweights=w
    Tweights=[4*d//x*v for v,x in zip(w,X)];Uweights=[d//(x*x)*abs(v) for v,x in zip(w,X)]
    rx=[x*(1+a*x) for x in X]
    for b in range(low,high+1):
        counts['ab_pairs']+=1
        rr=[v*(1+b*x) for v,x in zip(rx,X)]
        # Rounded radicals carry <2^-192 absolute error each.
        s=[isqrt(v<<384) for v in rr]
        s0,s1=signed(Sweights,s);S0,S1=s0*8*d,s1*8*d
        t0,t1=signed(Tweights,s);U=sum(v*(m+1) for v,m in zip(Uweights,s))
        if S1<0:S0,S1=-S1,-S0;t0,t1=-t1,-t0
        lo=b+1
        if S0<=0:
            if not exact_zero(w,rr):
                exc.append([i,k,j,a,b,'precision']);continue
            E=max(0,t0,-t1)
            if not E:
                exc.append([i,k,j,a,b,'linear_zero_or_precision']);continue
            hi=U//E
        else:
            # For S>0, -T-U/c<=Sc<=-T+U/c.
            for _ in range(3):
                e=ceilq(U,lo);lo=max(lo,ceilq(-t1-e,S1))
            e=ceilq(U,lo);hi=(-t0+e)//S0
        if hi<lo:continue
        counts['c_ranges']+=1;counts['c_candidates']+=hi-lo+1;counts['max_c']=max(counts['max_c'],hi)
        dest.write(json.dumps([i,k,j,a,b,lo,hi],separators=(',',':'))+'\n')
        if hi-lo+1>MAX_RANGE:large.append([i,k,j,a,b,lo,hi]);continue
        Ax=[(1+a*x)*(1+b*x) for x in X]
        for c in range(lo,hi+1):
            ys=[]
            for x,R in zip(X,Ax):
                v=R*(1+c*x);y=isqrt(v)
                if y*y!=v:break
                ys.append(y)
            if len(ys)==5 and sum(u*y for u,y in zip(w,ys))==0:
                hits.append(dict(form=[i,k],sign=j,abc=[a,b,c],ordinates=ys))
summary=dict(counts=counts,remaining_large=large,exceptions=exc,hits=hits)
(out/'third.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
print(counts,'large',len(large),'exceptional',exc,'models',sorted({tuple(v['abc']) for v in hits}),flush=True)
