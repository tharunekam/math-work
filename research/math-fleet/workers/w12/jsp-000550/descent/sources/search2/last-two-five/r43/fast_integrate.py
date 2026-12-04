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
# The Gaussian panel, fixed-point recurrence and bound arithmetic are common
# to the two coefficient problems. Load the reviewed source under a distinct name.
import importlib.util
src=Path(__file__).resolve().parents[3]/'c/ratio2-real-periods'/'fast_integrate.py'
spec=importlib.util.spec_from_file_location('ratio_two_panels',src)
shared=importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)
z,panels,panel_eval=shared.z,shared.panels,shared.panel_eval
FWD=[144,192,0,-600,0,192,81]
REV=FWD[::-1]

def evaluate(digits,binpath,workers,cross_check=False):
    ctx.dps=digits+35
    bits=math.ceil((digits+18)*3.322)
    a=(arb(4)/3).root(5)
    # Monotone dyadic approximants to (4/3)^(1/5). The rigorous residual is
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
    assert (81*a**6+192*a**5-600*a**3+192*a+144)>4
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
    for lo,hi in [(-cutoff,-2),(-2,-1),(-1,1),(1,2),(2,cutoff)]:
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
    mid=real[:5]
    whole=[neg[k]+sum(v[k] for v in mid)+pos[k] for k in range(2)]
    logs=[[-2*(sum(r[k] for r in mid[j:])+pos[k]) for k in range(2)] for j in [2,3,1,4]]
    logs.append([-2*v for v in whole])
    error=arb(0,fmpq(4,1<<bits))
    logs.append([-2*(neg[k]+mid[0][k]+mid[1][k]+mid[2][k]+real[5][k])+error for k in range(2)])
    return dict(denominator_power_of_ten=digits,
                real_period_columns=[[bound(q,digits) for q in row] for row in pp],
                two_point_logs_rows=[[bound(q,digits) for q in row] for row in logs])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--digits',type=int,default=18000)
    p.add_argument('--binary',required=True)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--cross-check',action='store_true')
    args=p.parse_args()
    print(json.dumps(evaluate(args.digits,args.binary,args.workers,args.cross_check),indent=2))
