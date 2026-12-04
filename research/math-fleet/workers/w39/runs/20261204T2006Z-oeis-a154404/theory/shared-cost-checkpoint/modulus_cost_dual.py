"""Prove a log-product cost bound for arbitrary-prime CRT coverings of fixed shifts."""
import argparse
import json
import math
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from first_joint_wheel import terms


@lru_cache(maxsize=1)
def smallest_factors(n):
    spf=np.arange(n+1,dtype=np.int32)
    for p in range(2, math.isqrt(n)+1):
        if spf[p]==p:
            window=spf[p*p::p]
            values=np.arange(p*p,n+1,p,dtype=np.int32)
            window[window==values]=p
    return spf


def groups(shifts, limit, cap, free):
    # The prime two is handled by the common parity of all shifts.
    spf=smallest_factors(min(limit, 10_000_000))
    relevant={p for p in range(3,cap+1,2) if spf[p]==p}
    differences = {a-b for i,a in enumerate(shifts) for b in shifts[:i]}
    if limit > 10_000_000:
        from sympy import factorint
    for difference in differences:
        x = difference
        if x >= len(spf):
            relevant.update(map(int,factorint(x).keys()))
        else:
            while x>1:
                p=int(spf[x]); relevant.add(p)
                while x%p==0:x//=p
    relevant.difference_update([2,*free])
    for p in sorted(relevant):
        residues=defaultdict(list)
        for i,z in enumerate(shifts):residues[z%p].append(i)
        for indices in residues.values():
            if p<=cap or len(indices)>1: yield p,indices


def run(args):
    fib,cats=terms(args.high)
    free={int(p):int(r) for item in args.free.split(',') if item for p,r in [item.split('=')]}
    z=sorted({f+c for f in fib for c in cats if f+c<=args.high and (f+c)%2==args.shift_parity and all((f+c)%p!=r for p,r in free.items())})
    rows=list(groups(z,args.high,args.cap,free))
    primes=sorted({p for p,_ in rows if p<=args.slack})
    slack={p:i+len(z) for i,p in enumerate(primes)}
    ii=[]; jj=[]; vv=[]; rhs=[]
    for i,(p,indices) in enumerate(rows):
        ii.extend([i]*len(indices)); jj.extend(indices); vv.extend([1]*len(indices))
        if p in slack:ii.append(i); jj.append(slack[p]); vv.append(-1)
        rhs.append(math.log2(p))
    c=np.concatenate([-np.ones(len(z)),np.ones(len(primes))])
    matrix=coo_matrix((vv,(ii,jj)),shape=(len(rows),len(c))).tocsc()
    bounds=[(0,math.log2(args.cap))]*len(z)+[(0,None)]*len(primes)
    sol=linprog(c,A_ub=matrix,b_ub=rhs,bounds=bounds,method='highs')
    if not sol.success:raise RuntimeError(sol.message)
    D=1024
    w=[math.floor(max(0,x)*D) for x in sol.x[:len(z)]]
    # All exact logarithms below mean floor(D log2 p)=floor(log2(p^D)).
    cap=(args.cap**D).bit_length()-1
    w=[min(cap,wi) for wi in w]
    slack_exact={}
    for p,indices in rows:
        budget=(p**D).bit_length()-1
        delta=sum(w[i] for i in indices)-budget
        if delta>0:
            slack_exact[p]=max(slack_exact.get(p,0),delta)
    bound=sum(w)-sum(slack_exact.values())
    answer={'max_shift':args.high,'shift_parity':args.shift_parity,'free_residues':free,
            'cap':args.cap,'scale':D,'shift_count':len(z),'modular_constraints':len(rows),
            'weight_by_shift':{q:wq for q,wq in zip(z,w) if wq},'positive_slack_by_prime':slack_exact,
            'lower_bound_numerator':bound,'lower_bound_bits':bound/D}
    args.out.write_text(json.dumps(answer,indent=2)+'\n')
    print('parity',args.shift_parity,'shifts',len(z),'constraints',len(rows),'positive_weights',sum(v>0 for v in w),'bound(bits)',bound/D,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--high',type=int,default=100000)
    ap.add_argument('--cap',type=int,default=31)
    ap.add_argument('--slack',type=int,default=199)
    ap.add_argument('--shift-parity',type=int,choices=(0,1),default=0)
    ap.add_argument('--free',default='')
    ap.add_argument('--out',required=True,type=Path)
    run(ap.parse_args())
