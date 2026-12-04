"""Certified real periods on rational rectangles and logarithms on the real oval."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import importlib.util
import json
import math
from pathlib import Path
import sys
from flint import acb, arb, ctx, fmpq
from integrate import bound, coefficients

sys.set_int_max_str_digits(0)
src=Path(__file__).resolve().parent.parent/'ratio2-real-periods'/'fast_integrate.py'
spec=importlib.util.spec_from_file_location('shared_panels',src)
shared=importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)

def evaluate(r,digits,binpath,workers,cross):
    ctx.dps=digits+35
    bits=math.ceil((digits+18)*3.322)
    f=coefficients(r)
    a=arb(r).root(5)
    assert 1<a<2 and sum(c*a**j for j,c in enumerate(f))>4
    approx=[F(1)]
    k=11 if cross else 8
    while True:
        k=min(k,bits+2)
        m=(a*(1<<k)).floor().unique_fmpz()
        assert m is not None
        approx.append(F(int(m),1<<k))
        if k==bits+2:break
        k*=2
    paths=[]
    def path(pol,vertices):
        ps=[]
        for s,t in zip(vertices,vertices[1:]):ps+=shared.panels(pol,shared.z(s),shared.z(t),bits)
        paths.append(ps)
    # Counterclockwise loops, launched at the right edge on the positive real sheet.
    # Loops 0/1 enclose b and one chosen upper root; loop 2 encloses b alone.
    l=F(-9,4) if cross else F(-5,2)
    d=F(-1,6) if cross else F(-1,8)
    up1=F(11,8) if cross else F(5,4)
    up2={4:F(1,2),6:F(5,8),12:F(3,4)}[r]+(F(1,16) if cross else 0)
    for h,u in [(F(1,4) if cross else F(0),up1),(F(9,4) if cross else F(2),up2),(F(-2),-d)]:
        path(f,[h,(h,u),(l,u),(l,d),(h,d),h])
    cutoff=5 if cross else 4
    path(f[::-1],[0,F(1,cutoff)])
    axis=list(map(F,[-2,-1]))+[F(-1,2)]+list(map(F,[1,2,cutoff]))
    for left,right in zip(axis,axis[1:]):
        path(f,[left,(left+2*right)/3,right] if cross else [left,right])
    path(f,approx)
    print('Taylor panels and terms',[(len(ps),sum(p[-1] for p in ps)) for ps in paths],file=sys.stderr,flush=True)
    flat=[p for path in paths for p in path]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        vals=list(pool.map(lambda p:shared.panel_eval(p,bits,binpath),flat))
    sums=[]
    for i,ps in enumerate(paths):
        row=vals[:len(ps)];del vals[:len(ps)]
        total=[acb(0),acb(0)];prev=None;start=None
        for left,right,v,w in row:
            if prev is None:
                if left.real<0:left,right,v,w=-left,-right,-v,-w
                assert left.real>0 and left.imag.contains(0)
                start=left
            elif prev.overlaps(-left):
                assert not prev.overlaps(left)
                left,right,v,w=-left,-right,-v,-w
            if prev is not None:assert prev.overlaps(left)
            total[0]+=v;total[1]+=w;prev=right
        if i<3:
            end=start if i<2 else -start
            assert prev.overlaps(end) and not prev.overlaps(-end)
        if i>=2:assert all(s.imag.contains(0) for s in total)
        sums.append([s.real for s in total])
    P=[[2*sums[j][k] for j in range(2)] for k in range(2)]
    # Orient each real sum by the positive first component of the straight arcs.
    for j in range(2):
        assert not P[0][j].contains(0)
        if P[0][j]<0:
            for k in range(2): P[k][j]=-P[k][j]
    pos=[sums[3][1],sums[3][0]]
    segs=sums[4:9]
    def right(j,k):return sum(v[k] for v in segs[j:])+pos[k]
    K=[right(0,k)-sums[2][k]/2 for k in range(2)]
    ids=[1,3,0,4]+([2] if r in (6,12) else [])
    logs=[[-2*right(j,k) for k in range(2)] for j in ids]
    logs.append([-4*v for v in K])
    error=arb(0,fmpq(4,1<<bits))
    logs.append([2*(right(3,k)-sums[9][k]-2*K[k])+error for k in range(2)])
    return dict(denominator_power_of_ten=digits,real_period_columns=[[bound(q,digits) for q in row] for row in P],
                two_point_logs_rows=[[bound(q,digits) for q in row] for row in logs])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('ratio',type=int,choices=(4,6,12))
    p.add_argument('--digits',type=int,required=True)
    p.add_argument('--binary',required=True)
    p.add_argument('--workers',type=int,default=3)
    p.add_argument('--cross-check',action='store_true')
    o=p.parse_args()
    print(json.dumps(evaluate(o.ratio,o.digits,o.binary,o.workers,o.cross_check),indent=2))
