"""Sieve the entire positive orbit of Sadowski's known five-mark family for a specified seed."""
import argparse
import json
from math import isqrt

import numpy as np
from sympy import primerange


def step(t,s):
    return 1057*t+184*s+736,6072*t+1057*s+4232


def slopes(t):
    return 1,12*t+7,12*t*t+19*t+8


def marks(t,s):
    return {t,4*t+1,(21*t+13+3*s)//2,(21*t+13-3*s)//2,
            (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}


def paper_periods(length,bound,seed):
    primes=[]
    for p in primerange(3,bound+1):
        start=(seed[0]%p,seed[1]%p)
        t,s=start
        orbit=[]
        while len(orbit)<length:
            orbit.append(t)
            a,b=step(t,s)
            t,s=a%p,b%p
            if (t,s)==start:
                break
        if (t,s)==start and length%len(orbit)==0:
            primes.append((int(p),orbit))
    return sorted(primes,key=lambda pr:(len(pr[1]),pr[0]))


def survivors(length,prime_bound,x_limit,seed):
    full=(1<<length)-1
    masks=[full]*(x_limit+1)
    log=[]
    for p,orbit in paper_periods(length,prime_bound,seed):
        active=[x for x in range(1,x_limit+1) if masks[x]]
        if not active: break
        residues={x%p for x in active}
        qr=np.zeros(p,dtype=bool)
        j=np.arange(p,dtype=np.int64)
        qr[(j*j)%p]=True
        t=np.array(orbit,dtype=np.int64)
        b=(12*t+7)%p
        c=(12*t*t+19*t+8)%p
        copies=full//((1<<len(orbit))-1)
        local={}
        for r in residues:
            vals=((1+r)*(1+(r*b)%p)%p)*((1+(r*c)%p)%p)%p
            bits=np.packbits(qr[vals],bitorder='little').tobytes()
            local[r]=int.from_bytes(bits,'little')*copies
        for x in active: masks[x] &= local[x%p]
        log.append([p,len(orbit),sum(1 for x in active if masks[x])])
    return masks,log


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--period',type=int,default=2520)
    a.add_argument('--prime-bound',type=int,default=4000)
    a.add_argument('--x-limit',type=int,default=10000)
    a.add_argument('--indices',type=int,default=128)
    a.add_argument('--seed',type=int,choices=(4,47),default=4)
    a.add_argument('--output',required=True)
    args=a.parse_args()
    seed=(args.seed,27 if args.seed==4 else 274)
    masks,log=survivors(args.period,args.prime_bound,args.x_limit,seed)
    surviving=[(x,mask) for x,mask in enumerate(masks) if x and mask]
    t,s=seed
    hits=[]
    for index in range(args.indices):
        b,c=slopes(t)[1:]
        known=marks(t,s)
        assert s*s==33*t*t+46*t+17 and len(known)==5 and min(known)>0
        for x in known:
            f=(1+x)*(1+b*x)*(1+c*x)
            assert isqrt(f)**2==f
            if x<=args.x_limit: assert masks[x]&(1<<(index%args.period))
        for x,mask in surviving:
            if not ((mask>>(index%args.period))&1):continue
            f=(1+x)*(1+b*x)*(1+c*x)
            if isqrt(f)**2==f:
                hits.append(dict(index=index,x=x,known=x in known))
                if x not in known:
                    print('SIX',index,t,x,sorted(known|{x}),flush=True)
        t,s=step(t,s)
    out=dict(common_period=args.period,x_limit=args.x_limit,prime_bound=args.prime_bound,
             primes_and_prefix_survivor_counts=log,excluded_all_indices=args.x_limit-len(surviving),
             seed=list(seed),surviving=[[x,[k for k in range(args.period) if mask&(1<<k)]] for x,mask in surviving],direct_indices=args.indices,
             direct_hits=hits)
    with open(args.output,'w') as f: json.dump(out,f,indent=1)
    print('surviving',len(surviving),'out of',args.x_limit,'residue classes',sum(mask.bit_count() for _,mask in surviving),'direct hits',len(hits))

if __name__=='__main__':main()
