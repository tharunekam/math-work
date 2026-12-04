#!/usr/bin/env python3
"""All-ratio, all-scale complementary slope ranges for the fixed-slope certificate."""
import argparse
import hashlib
import json
import math
import subprocess
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from time import perf_counter

from sympy import factorint, integer_nthroot, primerange

import complete_directions_v3 as v3
import fixed_slope_v1 as v1


def rational_scales(k,p,q,dmin,wnum,ps,w,data):
    step,h,offsets,t_num=data
    # Y = (b/a)/(p/q)^k = wnum/(w*ps) > 1.
    # J = (sum of squared positive offsets)*(1−q²/p²).
    # J/(Y−1)<x²<=J*Y/(Y−1)+h².
    numer=t_num*(p*p-q*q)
    denom=p*p*(wnum-w*ps)
    low=max(dmin,math.isqrt((numer*w*ps)//(q*q*denom))+1)
    high=math.isqrt((numer*wnum+h*h*denom)//(q*q*denom))
    return range(low+(step==2 and low%2==0),high+1,step)


def verify_early(k,p,q,dmin,D,data,stats):
    step,h,offsets,_=data
    mask=bytearray(b'\x01')*(D+1)
    mask[:dmin]=bytes(dmin)
    if step==2:
        mask[::2]=bytes((D+2)//2)
    stats['early_scales']+=mask.count(1)
    for s in sorted(primerange(k+1,5*k),key=lambda s:abs(s-2*k))[:24]:
        offsets_mod={(-j)%s for j in offsets}
        for j in range(s):
            if ((p*j)%s in offsets_mod) != ((q*j)%s in offsets_mod):
                mask[j::s]=bytes((D-j)//s+1)
    hits=[]
    d=mask.find(1)
    while d!=-1:
        stats['early_lcm_calls']+=1
        hit=v1.validate(k,p,q,d,step,h)
        if hit:
            hits.append(hit)
        d=mask.find(1,d+1)
    return hits


def run(k,qmax,maxcutoff,binary):
    data=v3.centered_data(k)
    step,h,offsets,t_num=data
    Q=math.lcm(*range(1,k+1))//k
    pairs=[]
    stats=Counter()
    hits=[]
    for q in range(1,qmax+1):
        for p in range(q+1,2*q):
            if math.gcd(p,q)>1 or (step==2 and p*q%2==0):
                continue
            wn,ps=Q*q**k,p**k
            if wn<=ps:
                continue
            dmin=max(v3.ceil_div(h+1,q),v3.ceil_div(k*step,p-q))
            D=max(dmin,min(maxcutoff,int(integer_nthroot(wn*t_num//(ps*q*q),3)[0])+1))
            hits+=verify_early(k,p,q,dmin,D,data,stats)
            first=Q*math.prod(D*q+j for j in offsets)//math.prod(D*p+j for j in offsets)+1
            last=(wn-1)//ps
            if first<=last:
                pairs.append((p,q,D,first,last))
            stats['slopes']+=1
    stats['nonempty_tail_windows']=len(pairs)
    factors=list(factorint(Q).items())
    lines=[f'{len(factors)} {len(pairs)}']+[f'{p} {2*e}' for p,e in factors]+[f'{lo} {hi}' for p,q,D,lo,hi in pairs]
    completed=subprocess.run([binary],input='\n'.join(lines)+'\n',capture_output=True,text=True,check=True)
    output=completed.stdout.splitlines()
    _,a_count,b_count=output[0].split()
    stats['largest_factor_group']=max(int(a_count),int(b_count))
    digest=hashlib.sha256()
    for line in output[1:]:
        j,w=map(int,line.split())
        p,q,D,first,last=pairs[j]
        assert first<=w<=last and Q*Q%w==0
        stats['tail_divisors']+=1
        digest.update(f'{j} {w}\n'.encode())
        for d in rational_scales(k,p,q,D+1,Q*q**k,p**k,w,data):
            stats['tail_scale_candidates']+=1
            fsmall=math.prod(d*q+j for j in offsets)
            fbig=math.prod(d*p+j for j in offsets)
            if Q*fsmall!=w*fbig:
                continue
            stats['tail_product_roots']+=1
            hit=v1.validate(k,p,q,d,step,h)
            if hit:
                hits.append(hit)
    return dict(k=k,Q=Q,windows=pairs,counts=dict(stats),divisors_sha256=digest.hexdigest(),hits=hits)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--kmin',type=int,required=True)
    ap.add_argument('--kmax',type=int,required=True)
    ap.add_argument('--qmax',type=int,required=True)
    ap.add_argument('--binary',type=Path,required=True)
    ap.add_argument('--maxcutoff',type=int,default=1500000)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    here=Path(__file__).resolve().parent
    sources=[Path(__file__),Path(v3.__file__),Path(v1.__file__),here/'interval_divisors.cpp',args.binary]
    report=dict(sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                parameters=vars(args)|dict(out=str(args.out),binary=str(args.binary)),
                scope='All allowed directions 1<p/q<2 with q<=qmax, all coefficient ratios, every common scale.',
                started=datetime.now(timezone.utc).isoformat(),runs=[])
    start=perf_counter()
    for k in range(args.kmin,args.kmax+1):
        row=run(k,args.qmax,args.maxcutoff,args.binary)
        report['runs'].append(row)
        report['elapsed_seconds']=perf_counter()-start
        tmp=args.out.with_suffix('.tmp')
        tmp.write_text(json.dumps(report,indent=2)+'\n')
        tmp.replace(args.out)
        print(k,row['counts'],len(row['hits']),flush=True)

if __name__=='__main__':
    main()
