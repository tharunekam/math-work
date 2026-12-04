#!/usr/bin/env python3
"""Exact bounded-height Erdős 677 search, by determinant strips and an AM–GM scale bound."""

import argparse
import hashlib
import json
import math
import random
from bisect import bisect_right
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from time import perf_counter

from sympy import factorint, integer_nthroot


def ceil_div(x, y):
    return -((-x) // y)


def root_bracket(a, b, k, S):
    target = b * S**k
    L = int(integer_nthroot(target // a, k)[0])
    assert a * L**k < target < a * (L+1)**k
    return L


def convergents(n, d):
    prev_p, last_p, prev_q, last_q = 0, 1, 1, 0
    while d:
        c, remainder = divmod(n, d)
        p, q = c*last_p+prev_p, c*last_q+prev_q
        yield p, q
        prev_p, last_p, prev_q, last_q = last_p, p, last_q, q
        n, d = d, remainder


def strip_directions(L, S, C, first, last, stats):
    """Cover r=p/q<alpha and alpha-r<C/q² on a denominator dyad [first,last]."""
    conv = list(convergents(L, S))
    denominators = [q for p, q in conv]
    Q = first
    while Q <= last:
        E = min(2*Q-1, last)
        p0, q0 = conv[bisect_right(denominators, Q)-1]
        inv = pow(p0, -1, q0) if q0 > 1 else 0
        theta = L*q0-S*p0
        # t=q0*p-p0*q, so S*t-theta*q=q0*(S*p-L*q).
        # Rectangular enclosure: -S*C/Q < S*p-L*q < E.
        margin = ceil_div(q0*S*C, Q)
        tmin = ceil_div(min(theta*Q, theta*E)-margin, S)
        tmax = (max(theta*Q, theta*E)+q0*E)//S
        for t in range(tmin, tmax+1):
            lower, upper = S*t-q0*E, S*t+margin
            low, high = Q, E
            if theta > 0:
                low, high = max(low, ceil_div(lower, theta)), min(high, upper//theta)
            elif theta < 0:
                low, high = max(low, ceil_div(upper, theta)), min(high, lower//theta)
            elif not lower <= 0 <= upper:
                continue
            residue = (-t*inv) % q0
            start = low + (residue-low) % q0
            for q in range(start, high+1, q0):
                p = (p0*q+t)//q0
                if p <= q or math.gcd(p,q) != 1:
                    continue
                error = L*q-S*p
                if error*q < S*C and error > -q:
                    yield p, q
        stats['denominator_blocks'] += 1
        Q = E+1


def centered_data(k):
    # Odd lengths use their integer center, even lengths twice their half-integer center.
    step = 1 if k % 2 else 2
    h = (k-1)*step//2
    offsets = tuple(range(-h, h+1, step))
    t_num = sum(j*j for j in offsets if j>0)
    return step, h, offsets, t_num


def directions(k, L, S, qmax, stats):
    step, h, _, t_num = centered_data(k)
    boundary = 2*h
    for q in range(1, min(qmax+1,boundary)):
        for p in range(q+1, ceil_div((L+1)*q, S)):
            if math.gcd(p,q) == 1:
                yield p,q
    # x=dq >= q >= 2h gives x²-h² >= 3x²/4.
    # C=ceil((4/3)*(t_num/k)*(hi-1/hi)).
    H = L+1
    C = ceil_div(4*t_num*(H*H-S*S), 3*k*H*S)
    yield from strip_directions(L,S,C,boundary,qmax,stats)


def exact_polynomial(d, p, q, a, b, offsets):
    return a*math.prod(d*p+j for j in offsets)-b*math.prod(d*q+j for j in offsets)


def monotone_root(p,q,a,b,k,offsets,dmin):
    # Caller has proved a*p^k < b*q^k. On this positive range F(dp)/F(dq)
    # strictly decreases: the paired offset ratios strictly decrease.
    def sign(d):
        return exact_polynomial(d,p,q,a,b,offsets)
    if sign(dmin)<0:
        return []
    hi = lo = dmin
    while sign(hi)>0:
        hi *= 2
    while lo<hi:
        mid=(lo+hi)//2
        if sign(mid)>0:
            lo=mid+1
        else:
            hi=mid
    return [lo] if sign(lo)==0 else []


def scale_roots(k,a,b,p,q,L,S,data,stats,disjoint=True):
    step,h,offsets,t_num = data
    if step==2 and not (p%2 and q%2):
        stats['impossible_center_parity'] += 1
        return []
    dmin = max(1,ceil_div(h+1,q),ceil_div(k*step,p-q) if disjoint else 1)
    # For even k, h+1 is even, whereas a legal centered-coordinate value is odd.
    # The explicit parity check below filters both odd centers.
    lo_err = L*q-S*p
    if lo_err <= 0:
        if a*p**k >= b*q**k:
            return []
        stats['monotone_fallback'] += 1
        roots = monotone_root(p,q,a,b,k,offsets,dmin)
    else:
        # A/B encloses V = T(r−1/r)/(alpha−r), with B_low for the lower bound.
        # V<x²<=V+h², so the d range is certified by these rational endpoints.
        A = t_num*(p*p-q*q)*S
        B_low, B_high = k*p*(lo_err+q), k*p*lo_err
        low = max(dmin, math.isqrt(A//(B_low*q*q))+1)
        high = math.isqrt((A+h*h*B_high)//(B_high*q*q))
        if low > high:
            stats['scale_window_empty'] += 1
            return []
        if high-low>16:
            stats['monotone_fallback'] += 1
            roots = monotone_root(p,q,a,b,k,offsets,dmin)
        else:
            roots = []
            for d in range(low,high+1):
                if step==2 and d%2==0:
                    continue
                stats['exact_scale_evaluations'] += 1
                if exact_polynomial(d,p,q,a,b,offsets)==0:
                    roots.append(d)
    return [d for d in roots if step==1 or d%2==1]


def sample_ratios(k, count, seed):
    """Select attainable ratios from starts sampled across a full period of D(n,k)."""
    rng=random.Random(seed+k)
    period=math.lcm(*range(1,k+1))
    starts=set(range(0,2*k+1)) | {rng.randrange(period) for _ in range(96)}
    defect_starts={}
    for n in sorted(starts):
        defect=math.prod(math.gcd(n+i,period) for i in range(1,k+1))//period
        defect_starts.setdefault(defect,n)
    defects=sorted(defect_starts)
    witnesses={}
    for i,x in enumerate(defects):
        for y in defects[i+1:]:
            frac=Fraction(y,x)
            if frac not in witnesses:
                witnesses[frac]=(defect_starts[x],defect_starts[y])
    values=sorted(witnesses)
    if len(values)>count:
        chosen={values[(len(values)-1)*j//(count-1)] for j in range(count)}
    else:
        chosen=set(values)
    out=[]
    for v in sorted(chosen):
        n,m=witnesses[v]
        if m<n+k:
            m+=ceil_div(n+k-m,period)*period
        assert n+k<=m and (period//k)%(v.numerator*v.denominator)==0
        out.append((v.denominator,v.numerator,(n,m)))
    return out


def all_ratios(k):
    period=math.lcm(*range(1,k+1))
    pairs=[(1,1)]
    for p,e in factorint(period//k).items():
        factors=[p**j for j in range(1,e+1)]
        pairs=[v for a,b in pairs for v in [(a,b)]+[(a*x,b) for x in factors]+[(a,b*x) for x in factors]]
    return [(a,b,None) for a,b in pairs if a<b]


def run(k,qmax,ratios,digits):
    S=10**digits
    data=centered_data(k)
    step,h,offsets,_=data
    stats=Counter()
    solutions=[]
    manifest=hashlib.sha256()
    per_ratio=[]
    for a,b,witness in ratios:
        local=Counter()
        L=root_bracket(a,b,k,S)
        for p,q in directions(k,L,S,qmax,local):
            local['directions']+=1
            for d in scale_roots(k,a,b,p,q,L,S,data,local):
                n,m=(d*q-h)//step-1,(d*p-h)//step-1
                assert n>=0 and m>=n+k
                assert a*math.prod(range(m+1,m+k+1))==b*math.prod(range(n+1,n+k+1))
                left,right=math.lcm(*range(n+1,n+k+1)),math.lcm(*range(m+1,m+k+1))
                solutions.append(dict(k=k,a=a,b=b,d=d,p=p,q=q,n=n,m=m,lcm_left=left,lcm_right=right,equal=(left==right)))
        per_ratio.append(dict(a=a,b=b,defect_witness=witness,stats=dict(local)))
        manifest.update(f'{a}/{b} {L} {sorted(local.items())}\n'.encode())
        stats.update(local)
    return dict(k=k,ratios=len(ratios),counts=dict(stats),per_ratio_sha256=manifest.hexdigest(),
                sample_records=per_ratio if len(per_ratio)<=1000 else None,solutions=solutions)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lengths',required=True,help='comma-separated lengths or inclusive a-b')
    ap.add_argument('--qmax', required=True,type=int)
    ap.add_argument('--digits',type=int,default=75)
    ap.add_argument('--sample',type=int,default=12,help='0 uses all necessary coefficient ratios')
    ap.add_argument('--seed',type=int,default=677)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    assert args.qmax>=1 and (args.sample==0 or args.sample>=2)
    lengths=[]
    for part in args.lengths.split(','):
        bounds=list(map(int,part.split('-')))
        lengths.extend(range(bounds[0],bounds[-1]+1))
    assert all(k>=2 for k in lengths)
    start=perf_counter()
    report=dict(method='complete determinant strips and AM–GM scale windows, v3',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                started=datetime.now(timezone.utc).isoformat(),parameters=vars(args)|{'out':str(args.out)},
                coverage='all primitive center directions with q<=qmax for each selected ratio; every admissible common scale',
                runs=[])
    for k in lengths:
        ratios=sample_ratios(k,args.sample,args.seed) if args.sample else all_ratios(k)
        row=run(k,args.qmax,ratios,args.digits)
        report['runs'].append(row)
        report['elapsed_seconds']=perf_counter()-start
        report['last_updated']=datetime.now(timezone.utc).isoformat()
        tmp=args.out.with_suffix('.tmp')
        tmp.write_text(json.dumps(report,indent=2)+'\n')
        tmp.replace(args.out)
        print(k,len(ratios),row['counts'],len(row['solutions']),flush=True)


if __name__=='__main__':
    main()
