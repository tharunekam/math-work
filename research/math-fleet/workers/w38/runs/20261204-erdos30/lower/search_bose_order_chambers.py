#!/usr/bin/env python3
"""Search integer gap vectors with the distance order of an affine Bose ruler."""
import argparse
from itertools import accumulate, combinations
import json
from math import gcd
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp, linprog

from verify_bose_window_gain import binary_set, prime_set


def extension_set(p,e):
    """Construct F_(p^(2e)) with T as primitive root; test the entire cycle."""
    degree=2*e
    q=p**e
    size=q*q
    place=[p**k for k in range(degree)]
    def add(a,b):
        return sum(((a//v+b//v)%p)*v for v in place)
    for low in range(1,size):
        if low%p==0:
            continue
        coeff=[(low//v)%p for v in place]
        powers=[1]
        x=p
        while x!=1 and len(powers)<size:
            powers.append(x)
            carry=x//place[-1]
            shifted=p*x % size
            x=sum(((shifted//v-carry*c)%p)*v for v,c in zip(place,coeff))
        if x==1 and len(powers)==size-1:
            break
    else:
        raise AssertionError("No primitive polynomial")
    assert sorted(powers)==list(range(1,size))
    log={x:i for i,x in enumerate(powers)}
    return sorted(log[add(powers[1],y)] for y in [0]+powers[::q+1])


def base(q):
    if q in (4,8,16):
        return binary_set(q,{4:19,8:67,16:285}[q])
    for p in (2,3,5,7):
        e,n=0,q
        while n%p==0:
            n//=p
            e+=1
        if n==1 and e>1:
            return extension_set(p,e)
    return prime_set(q)


def candidates(q):
    s, m = base(q), q*q-1
    canonical = {}
    maxgap = 0
    unit_count = 0
    for u in range(1, m):
        if gcd(u,m) != 1:
            continue
        unit_count += 1
        a = sorted((u*z) % m for z in s)
        gaps = tuple(a[i+1]-a[i] for i in range(q-1))+(a[0]+m-a[-1],)
        maxgap = max(maxgap,max(gaps))
        for i in range(q):
            g = tuple(gaps[(i+j)%q] for j in range(q-1))
            key = min(g,g[::-1])
            if key not in canonical:
                canonical[key] = (g, u, a[i])
    return s,m-maxgap,unit_count,sorted(canonical.values(),key=lambda t:(sum(t[0]),t[0]))


def distance_order(g):
    a = (0, *accumulate(int(v) for v in g))
    e = sorted(combinations(range(len(a)),2), key=lambda ij: a[ij[1]]-a[ij[0]])
    assert len({a[j]-a[i] for i,j in e}) == len(e)
    return e


def matrix(g, order):
    e = np.zeros((len(order),len(g)), dtype=int)
    for row,(i,j) in enumerate(order):
        e[row,i:j]=1
    return np.diff(e,axis=0)


def run(q,limit,seconds):
    s,baseline,uc,cases = candidates(q)
    report = dict(q=q, modulus=q*q-1, parent=s, unit_count=uc,
                  exact_best_affine_crop_span=baseline,
                  reversal_reduced_linearizations=len(cases), chambers_tried=0,
                  lp_screened=0, integer_solver_calls=0, witnesses=[])
    best = baseline
    for g,u,t in cases[:limit]:
        report['chambers_tried']+=1
        order = distance_order(g)
        c = matrix(g,order)
        ones = np.ones(q-1)
        lp = linprog(ones,A_ub=-c,b_ub=-np.ones(len(c)),bounds=(1,None),method='highs')
        if not lp.success or lp.fun > best-1+1e-6:
            # This is a search filter, never an exact infeasibility certificate.
            report['lp_screened']+=1
            continue
        trial = np.rint(lp.x).astype(int)
        if np.min(c @ trial)<1 or np.min(trial)<1 or sum(trial)>=best:
            report['integer_solver_calls']+=1
            opt = milp(ones,integrality=ones,bounds=Bounds(ones,np.inf),
                       constraints=LinearConstraint(c,1,np.inf),
                       options=dict(time_limit=seconds,mip_rel_gap=0.0))
            if opt.x is None:
                continue
            trial = np.rint(opt.x).astype(int)
        trial = tuple(map(int,trial))
        if min(trial)<1 or sum(trial)>=best or distance_order(trial)!=order:
            continue
        value = sum(trial)
        assert (c@np.array(trial)).min()>=1
        marks = [0,*accumulate(trial)]
        report['witnesses'].append(dict(span=value, unit=u, anchor=t,
            input_marks=[0,*accumulate(g)], marks=marks,
            positive_differences=sorted(b-a for a,b in combinations(marks,2))))
        best = value
    return report


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--orders',type=int,nargs='+',default=[5,7,8,11,13,16])
    parser.add_argument('--limit',type=int,default=10**6)
    parser.add_argument('--seconds',type=float,default=.5)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    out=[]
    for q in args.orders:
        r=run(q,args.limit,args.seconds)
        out.append(r)
        args.output.write_text(json.dumps(out,indent=2)+'\n')
        print(q,r['exact_best_affine_crop_span'],r['chambers_tried'],
              [w['span'] for w in r['witnesses']],flush=True)


if __name__=='__main__':
    main()
