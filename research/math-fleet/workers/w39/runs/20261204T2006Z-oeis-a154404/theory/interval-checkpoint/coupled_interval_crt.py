"""Optimize whole half-residue families jointly, then join the exact CRT intervals."""

import argparse
import array
import bisect
import itertools
import json
import math
from pathlib import Path

import numpy as np

from first_joint_wheel import terms
from interval_crt import congruence


def subsets(primes):
    for n in range(len(primes)+1):
        sign = (-1)**n
        for subset in itertools.combinations(primes,n):
            yield sign, math.prod(subset)


def select(primes, shifts, weights, limit):
    m=math.prod(primes)
    # Inclusion-exclusion of the events r=z mod p over the small prime inventory.
    # Every score equals the sum of the weights of shifts z still coprime to r-z.
    score=np.zeros(m,dtype=np.int64)
    for sign,q in subsets(primes):
        base=np.zeros(q,dtype=np.int64)
        np.add.at(base,shifts%q,weights)
        score.reshape(-1,q)[:] += sign*base
    quantile=np.partition(score,limit-1)[limit-1]
    good=np.flatnonzero(score<quantile)
    ties=np.flatnonzero(score==quantile)
    selected=np.concatenate((good,ties[:limit-len(good)]))
    assert len(selected)==limit
    probability=np.zeros(len(shifts),dtype=np.int64)
    for sign,q in subsets(primes):
        frequencies=np.bincount(selected%q,minlength=q)
        probability+=sign*frequencies[shifts%q]
    assert np.all((0<=probability)&(probability<=limit))
    return selected,probability


def run(args):
    low,upper=1<<61,1<<62
    tail=tuple(map(int,args.tail.split(",")))
    assert len(tail)==3 and all(0<=r<p for p,r in zip((29,31,53),tail))
    core={2:1,3:1,17:0,19:2,**dict(zip((29,31,53),tail))}
    r0,d=congruence(core)
    fib,cats=terms(upper)
    shifts=np.array(sorted({f+c for f in fib for c in cats if f+c<=upper-3 and math.gcd(r0-f-c,d)==1}),dtype=np.int64)
    p0=(5,11,41,43,47)
    p1=(7,13,23,37,59)
    m0,m1=map(math.prod,(p0,p1))
    assert math.gcd(m0,m1)==1
    weight=np.ones(len(shifts),dtype=np.int64)
    for step in range(args.rounds):
        left,wleft=select(p0,shifts,weight,args.keep)
        right,weight=select(p1,shifts,wleft,args.keep)
        print("round",step,"exact average surviving shifts",
              int(np.dot(weight,wleft))/args.keep**2,flush=True)
    m=m0*m1
    begin=(low-r0+d-1)//d
    end=(upper-1-r0)//d
    assert 0<=begin<=end<m
    def contributions(values, q, other):
        inv_d=pow(d,-1,q)
        crt=other*pow(other,-1,q)
        return [(((int(v)-r0)*inv_d%q)*crt)%m for v in values]
    a=contributions(left,m0,m1)
    b=sorted(contributions(right,m1,m0))
    prefix=Path(args.prefix)
    count=0
    with prefix.with_suffix(".bin").open("wb") as output:
        buf=array.array("Q")
        for x in a:
            for lo,hi,carry in [(begin-x,end-x,0),(m+begin-x,m+end-x,m)]:
                i=bisect.bisect_left(b,lo)
                j=bisect.bisect_right(b,hi)
                for y in b[i:j]:
                    n=r0+d*(x+y-carry)
                    assert low<=n<upper
                    buf.append(n)
                    count+=1
                if len(buf)>=65536:
                    buf.tofile(output)
                    buf=array.array("Q")
        buf.tofile(output)
    prefix.with_suffix(".shifts").write_text("\n".join(map(str,shifts))+"\n")
    summary={"lower":low,"upper":upper,"core":core,"left_primes":p0,"right_primes":p1,
             "left_period":m0,"right_period":m1,"kept_each_side":args.keep,"rounds":args.rounds,
             "nominal_joint_vectors":args.keep**2,"full_modulus":d*m,"actual_targets":count,
             "mean_surviving_shifts_over_all_vectors_numerator":int(np.dot(weight,wleft)),
             "mean_surviving_shifts_denominator":args.keep**2}
    prefix.with_suffix(".json").write_text(json.dumps(summary,indent=2)+"\n")
    print(summary,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--keep",type=int,default=30000)
    ap.add_argument("--rounds",type=int,default=3)
    ap.add_argument("--tail",default="1,8,38")
    ap.add_argument("--prefix",required=True)
    run(ap.parse_args())
