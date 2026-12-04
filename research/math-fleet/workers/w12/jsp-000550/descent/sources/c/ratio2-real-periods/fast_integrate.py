"""Certified integration by rational Taylor panels, including a dyadic bit burst."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import json
import math
from pathlib import Path
import subprocess
import sys
from flint import acb, arb, ctx, fmpq
from integrate import bound

sys.set_int_max_str_digits(0)
FWD=[36,32,0,-100,0,32,9]
REV=FWD[::-1]
ONE=(F(1),F(0))

def z(v):
    return v if isinstance(v,tuple) else (F(v),F(0))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def scale(a,s):return (a[0]*s,a[1]*s)
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def div(a,b):return scale(mul(a,(b[0],-b[1])),1/(b[0]*b[0]+b[1]*b[1]))
def ball(a):return acb(*(arb(fmpq(v.numerator,v.denominator)) for v in a))
def power(a):
    p=[ONE]
    for i in range(6):p.append(mul(p[-1],a))
    return p

def panels(f,left,right,bits):
    if left==right:return []
    center=scale(add(left,right),F(1,2)); step=scale(sub(right,left),F(1,2))
    cp=power(center);hp=power(step)
    pol=[mul(hp[k],(sum(f[j]*math.comb(j,k)*cp[j-k][0] for j in range(k,7)),
                     sum(f[j]*math.comb(j,k)*cp[j-k][1] for j in range(k,7)))) for k in range(7)]
    coeff=[div(v,pol[0]) for v in pol[1:]]
    den=math.lcm(*(v.denominator for c in coeff for v in c))
    q=[(int(a*den),int(b*den)) for a,b in coeff]
    def fits(k):return 2*sum((abs(a)+abs(b))<<(k*j) for j,(a,b) in enumerate(q,1))<=den
    if not fits(2):
        return panels(f,left,center,bits)+panels(f,center,right,bits)
    lo=2;hi=4
    while fits(hi) and hi<bits:lo=hi;hi*=2
    while hi-lo>1:
        k=(lo+hi)//2
        if fits(k):lo=k
        else:hi=k
    n=(bits+10+lo-1)//lo
    lc=add(ONE,tuple(sum(c[i]*(-1)**j for j,c in enumerate(coeff,1)) for i in range(2)))
    rc=add(ONE,tuple(sum(c[i] for c in coeff) for i in range(2)))
    return [(center,step,pol[0],lc,rc,den,q,n)]

def panel_eval(p,bits,binpath):
    c,h,g0,lc,rc,den,q,n=p
    inputs=' '.join(map(str,[bits,n,den]+[w for pair in q for w in pair]))
    receipt=subprocess.run([binpath],input=inputs,text=True,capture_output=True,check=True)
    assert not receipt.stderr
    vals=[int(v,16) for v in receipt.stdout.split()]
    # Each series coefficient component has at most two fixed-point units of
    # error, each division adds less than one, and the Taylor tail costs <1.
    error=3*n+2;sc=1<<bits
    def enclosure(k):return acb(*(arb(fmpq(j,sc),fmpq(error,sc)) for j in vals[k:k+2]))
    even,odd=enclosure(0),enclosure(2)
    y=ball(g0).sqrt();cc,hh=ball(c),ball(h)
    return (y*ball(lc).sqrt(),y*ball(rc).sqrt(),
            2*hh*even/y,2*hh*(cc*even+hh*odd)/y)

def evaluate(digits,binpath,workers,cross_check=False):
    ctx.dps=digits+35
    bits=math.ceil((digits+18)*3.322)
    a=arb(2).root(5)
    # Monotone dyadic approximants to 2^(1/5). The rigorous residual is
    # bounded directly on [1,1.2], where f stays positive locally at a.
    approx=[F(1)]
    k=11 if cross_check else 8
    while True:
        k=min(k,bits+2)
        m=(a*(1<<k)).floor().unique_fmpz()
        assert m is not None
        approx.append(F(int(m),1<<k))
        if k==bits+2:break
        k*=2
    assert (9*a**6+32*a**5-100*a**3+32*a+36)>4
    paths=[]
    def path(f,vertices):
        ps=[]
        for left,right in zip(vertices,vertices[1:]):ps+=panels(f,z(left),z(right),bits)
        paths.append(ps)
    cutoff=5 if cross_check else 4
    r1=(F(-13,4),F(1,4),F(7,4)) if cross_check else (F(-3),F(0),F(3,2))
    r2=(F(-5,4),F(7,4),F(9,8)) if cross_check else (F(-1),F(2),F(1))
    for lo,hi,up in [r1,r2]:
        path(FWD,[lo,hi,(hi,up),(lo,up),lo])
    path(REV,[0,F(-1,cutoff)])
    path(REV,[0,F(1,cutoff)])
    for lo,hi in [(-cutoff,-1),(-1,1),(1,2),(2,cutoff)]:
        path(FWD,[lo,F(2*lo+hi,3),hi] if cross_check else [lo,hi])
    path(FWD,approx)
    print('Taylor panels and terms',[(len(ps),sum(p[-1] for p in ps)) for ps in paths],file=sys.stderr,flush=True)
    flat=[p for path in paths for p in path]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        vals=list(pool.map(lambda p:panel_eval(p,bits,binpath),flat))
    sums=[]
    for i,path in enumerate(paths):
        row=vals[:len(path)];del vals[:len(path)]
        total=[acb(0),acb(0)];prev=None;start=None
        for left,right,v,w in row:
            if prev is None:
                start=left
                assert left.real>0 and left.imag.contains(0)
            elif prev.overlaps(-left):
                assert not prev.overlaps(left)
                left,right,v,w=-left,-right,-v,-w
            if prev is not None:assert prev.overlaps(left)
            total[0]+=v; total[1]+=w;prev=right
        if i<2:assert prev.overlaps(start) and not prev.overlaps(-start)
        sums.append(total)
    pp=[[2*sums[j][i].real for j in range(2)] for i in range(2)]
    # Each rectangle yields the arc cycle up to orientation. Fix the signs
    # by the already certified positive/negative first coordinates.
    for j,sign in enumerate([1,-1]):
        assert not pp[0][j].contains(0)
        if sign*pp[0][j]<0:
            for i in range(2):pp[i][j]=-pp[i][j]
    # Along the negative tail, s=1/t runs from 0 to -1/4.
    # dt/sqrt(f(t))=s ds/sqrt(rev(s)), t dt/sqrt(f(t))=ds/sqrt(rev(s)).
    neg=[sums[2][1].real,sums[2][0].real]
    pos=[sums[3][1].real,sums[3][0].real]
    real=[[v.real for v in row] for row in sums[4:]]
    mid=real[:4]
    whole=[neg[k]+sum(v[k] for v in mid)+pos[k] for k in range(2)]
    logs=[[-2*(sum(r[k] for r in mid[j:])+pos[k]) for k in range(2)] for j in [1,2,3]]
    logs.append([-2*v for v in whole])
    error=arb(0,fmpq(4,1<<bits))
    logs.append([-2*(neg[k]+mid[0][k]+mid[1][k]+real[4][k])+error for k in range(2)])
    return dict(denominator_power_of_ten=digits,
                real_period_columns=[[bound(q,digits) for q in row] for row in pp],
                two_point_logs_rows=[[bound(q,digits) for q in row] for row in logs])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--digits',type=int,default=8500)
    p.add_argument('--binary',required=True)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--cross-check',action='store_true')
    args=p.parse_args()
    print(json.dumps(evaluate(args.digits,args.binary,args.workers,args.cross_check),indent=2))
