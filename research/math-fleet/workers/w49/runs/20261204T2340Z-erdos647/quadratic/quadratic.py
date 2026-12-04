"""Square-parameter CRT search for an endpoint of Erdős 647."""
import argparse
import hashlib
import json
import math
import time
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).parent
from certificates import PrimeCertificates, evaluate, small_primes

W = 360360
KS = (1,2,3,4,5,6,8,9,10,12,18,20,24)
PS = small_primes(25000)
C = 17*19*23*29


def design():
    B, modulus = 0, 1
    choices = []
    for p in [p for p in PS if 17<=p<=71]:
        blocked={k%p for k in KS}
        squares=[W*C*x*x%p for x in range(p)]
        scores=[sum((s+W*b)%p not in blocked for s in squares) for b in range(p)]
        peak=max(scores)
        # Separate the constructed endpoints from both preceding affine families.
        options=[b for b,v in enumerate(scores) if v==peak and (p!=17 or W*b%17==16)]
        b=min(options,key=lambda b:(b-B)*pow(modulus,-1,p)%p)
        B+=modulus*((b-B)*pow(modulus,-1,p)%p)
        modulus*=p
        choices.append([p,b,peak])
    return B,choices


def roots(A,B):
    rules=[]
    for p in PS:
        if p<17:
            continue
        aa,bb=W*A%p,W*B%p
        if not aa:
            assert all(bb!=k%p for k in KS)
            continue
        # Tabulate the unique nonnegative square root at most p/2.
        xs=np.arange((p+1)//2,dtype=np.int64)
        sqrt=np.full(p,-1,dtype=np.int64)
        sqrt[(xs*xs)%p]=xs
        ainv=pow(aa,-1,p)
        rs=set()
        for k in KS:
            x=int(sqrt[(k-bb)*ainv%p])
            if x>=0:
                rs.update([x,(-x)%p])
        if rs:
            rules.append((p,sorted(rs)))
    return rules


def run(first,count,chunk):
    B,choices=design()
    n=lambda x: W*(C*x*x+B)
    assert n(first)>5*10**24 and W*B%17==16
    assert all(W%k==0 and 4*sum(k%d==0 for d in range(1,k+1))>k+2 and (k*25000)**2<n(first)-k for k in KS)
    # A perfect rational square discriminant would force a reducible shifted quadratic.
    for k in KS:
        discr=-4*W*C*(W*B-k)
        assert discr<0
    rules=roots(C,B)
    cert=PrimeCertificates()
    survivors=[]
    start=time.monotonic()
    for offset in range(0,count,chunk):
        lo=first+offset
        size=min(chunk,count-offset)
        alive=np.ones(size,dtype=np.bool_)
        for p,rs in rules:
            phase=lo%p
            for r in rs:
                alive[(r-phase)%p::p]=False
        for idx in np.flatnonzero(alive):
            x=lo+int(idx)
            row=evaluate(n(x),cert)
            row['x']=x
            survivors.append(row)
        if (offset//chunk+1)%8==0:
            print(offset+size,'candidates,',len(survivors),'survivors,',round(time.monotonic()-start,1),'s',flush=True)
    payload={'wheel':W,'quadratic_C':C,'quadratic_B':B,'crt_choices':choices,
             'first_x':first,'last_x':first+count-1,'count':count,'n_min':n(first),'n_max':n(first+count-1),
             'shifts':KS,'prime_cutoff':25000,'active_prime_rows':len(rules),
             'rows':survivors,'primality_certificates':cert.entries}
    raw=(json.dumps(payload,separators=(',',':'))+'\n').encode()
    (HERE/'quadratic-evidence.json').write_bytes(raw)
    hist=Counter(row['first_failure'] for row in survivors)
    best=sorted(survivors,key=lambda r:-(r['first_failure'] or 10**20))[:1]
    compact={k:v for k,v in payload.items() if k not in ['rows','primality_certificates']}
    compact.update(survivors=len(survivors),failure_histogram=dict(sorted(hist.items())),
                   full_witness_count=hist[None],best=best,evidence_sha256=hashlib.sha256(raw).hexdigest(),
                   prime_certificates=len(cert.entries))
    (HERE/'result.json').write_text(json.dumps(compact,indent=2)+'\n')
    print('Finished',len(survivors),'survivors',hist,'best',[(r['n'],r['first_failure']) for r in best],flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first',type=int,default=123456789)
    parser.add_argument('--count',type=int,default=2**28)
    parser.add_argument('--chunk',type=int,default=2**21)
    args=parser.parse_args()
    run(args.first,args.count,args.chunk)
