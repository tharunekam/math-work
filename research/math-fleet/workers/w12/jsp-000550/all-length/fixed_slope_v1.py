#!/usr/bin/env python3
"""Unbounded-scale LCM search on every selected primitive center slope, across ALL defect ratios."""
import argparse
import hashlib
import json
import math
from collections import Counter
from datetime import datetime, timezone
from functools import cache
from pathlib import Path
from time import perf_counter

from sympy import integer_nthroot, primerange

import complete_directions_v3 as v3


@cache
def prime_filters(k):
    step,h,offsets,_=v3.centered_data(k)
    primes=sorted(primerange(k+1,5*k),key=lambda s:abs(s-2*k))[:16]
    return [(s,tuple((c%s) in {(-j)%s for j in offsets} for c in range(s))) for s in primes]


def validate(k,p,q,d,step,h):
    n,m=(d*q-h)//step-1,(d*p-h)//step-1
    assert n>=0 and m>=n+k
    left=math.lcm(*range(n+1,n+k+1))
    right=math.lcm(*range(m+1,m+k+1))
    return dict(k=k,p=p,q=q,d=d,n=n,m=m,lcm_left=left,lcm_right=right) if left==right else None


def run(k,qmax,all_below,wcap):
    step,h,offsets,Tnum=v3.centered_data(k)
    Q=math.lcm(*range(1,k+1))//k
    Q2=Q*Q
    stats=Counter()
    hits=[]
    rows=[]
    for q in range(1,qmax+1):
        if step==2 and q%2==0:
            continue
        qs=q**k
        pmax=int(integer_nthroot(Q*qs-1,k)[0])
        for p in range(q+1,pmax+1):
            if math.gcd(p,q)>1 or (step==2 and p%2==0):
                continue
            ps=p**k
            wnum=Q*qs
            if p<2*q and not (q<=all_below and wnum<=wcap*ps):
                continue
            stats['slopes']+=1
            dmin=max(1,v3.ceil_div(h+1,q),v3.ceil_div(step*k,p-q))
            # This cutoff optimizes runtime only. Both adjoining ranges are exhaustive.
            D=max(dmin,int(integer_nthroot((wnum*Tnum)//(ps*q*q),3)[0])+1)
            allowed=list(range(dmin+(step==2 and dmin%2==0),D+1,step))
            stats['early_scales']+=len(allowed)
            for s,member in prime_filters(k):
                good=tuple(member[p*j%s]==member[q*j%s] for j in range(s))
                allowed=[d for d in allowed if good[d%s]]
                if not allowed:
                    break
            stats['early_exact_lcm_pairs']+=len(allowed)
            for d in allowed:
                hit=validate(k,p,q,d,step,h)
                if hit:
                    hits.append(hit)
            # For d>D all possible integer W must lie strictly between W(D) and W_infty.
            fsmall=math.prod(D*q+j for j in offsets)
            fbig=math.prod(D*p+j for j in offsets)
            wfirst=Q*fsmall//fbig+1
            wlast=(wnum-1)//ps
            stats['tail_integer_candidates']+=max(0,wlast-wfirst+1)
            divs=0
            for w in range(wfirst,wlast+1):
                if Q2%w:
                    continue
                g=math.gcd(Q,w)
                a,b=w//g,Q//g
                assert a<b and Q%(a*b)==0 and a*ps<b*qs
                divs+=1
                for d in v3.monotone_root(p,q,a,b,k,offsets,D+1):
                    if step==2 and d%2==0:
                        continue
                    stats['tail_product_roots']+=1
                    hit=validate(k,p,q,d,step,h)
                    if hit:
                        hits.append(hit)
            stats['tail_divisor_candidates']+=divs
            rows.append((p,q,D,wfirst,wlast,divs))
    return dict(k=k,Q=Q,stats=dict(stats),slopes=rows,hits=hits)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--kmin',type=int,required=True)
    ap.add_argument('--kmax',type=int,required=True)
    ap.add_argument('--qmax',type=int,required=True)
    ap.add_argument('--all-below-q',type=int,default=2)
    ap.add_argument('--wcap',type=int,default=10**10)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    report=dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                v3_sha256=hashlib.sha256(Path(v3.__file__).read_bytes()).hexdigest(),
                parameters=vars(args)|dict(out=str(args.out)),started=datetime.now(timezone.utc).isoformat(),
                coverage='All admissible common scales and every defect ratio at each listed slope, plus parity-impossible slopes and r>=Q^(1/k) by the analytic bound.',
                slope_fields=['p','q','D','first_tail_W','last_tail_W','tail_divisors'],runs=[])
    t=perf_counter()
    for k in range(args.kmin,args.kmax+1):
        row=run(k,args.qmax,args.all_below_q,args.wcap)
        report['runs'].append(row)
        report['elapsed_seconds']=perf_counter()-t
        report['last_updated']=datetime.now(timezone.utc).isoformat()
        tmp=args.out.with_suffix('.tmp')
        tmp.write_text(json.dumps(report,indent=2)+'\n')
        tmp.replace(args.out)
        print(k,row['stats'],len(row['hits']),flush=True)

if __name__=='__main__':
    main()
