"""List small-integer representatives of multi-choice shared-prime constraints by interval joining."""

import argparse
import array
import bisect
import json
import math
import random
from pathlib import Path

import numpy as np

from first_joint_wheel import terms


def congruence(residues):
    m = math.prod(residues)
    r = sum(v*(m//p)*pow(m//p,-1,p) for p,v in residues.items()) % m
    return r,m


def combinations(parts, m):
    out = [0]
    for contributions in parts:
        out = [(a+b)%m for a in out for b in contributions]
    return out


def run(args):
    low, upper = 1<<args.bits, 1<<(args.bits+1)
    core = {2:1, 3:1, 17:0, 19:2, 29:1, 31:8, 53:38}
    r0, d = congruence(core)
    fib,cats = terms(upper)
    shifts = sorted({f+c for f in fib for c in cats
                     if f+c <= upper-3 and math.gcd(r0-f-c,d)==1})
    primes = (5,7,11,13,23,37,41,43,47,59,61,67)
    sizes = tuple(map(int,args.sizes.split(",")))
    primes = primes[:len(sizes)]
    assert len(primes)==len(sizes) and all(1<=k<p for p,k in zip(primes,sizes))
    nrng = np.random.default_rng(args.seed)
    rng = random.Random(args.seed)
    arr = [np.array([z%p for z in shifts]) for p in primes]
    allowed = [list(rng.sample(range(p),k)) for p,k in zip(primes,sizes)]
    for sweep in range(20):
        order = list(range(len(primes)))
        rng.shuffle(order)
        for i in order:
            weights = nrng.uniform(.94,1.06,len(shifts))
            for j in order:
                if j!=i:
                    weights *= 1-np.isin(arr[j],allowed[j])/sizes[j]
            scores = np.bincount(arr[i],weights=weights,minlength=primes[i])
            allowed[i] = list(map(int,np.argsort(-scores)[:sizes[i]]))
    # N = r0+d*k. Each factor below constrains k. The two sides are summed modulo m.
    m = math.prod(primes)
    lower_k = (low-r0+d-1)//d
    upper_k = (upper-1-r0)//d
    assert 0<=lower_k<=upper_k<m
    parts = [[],[]]
    counts = [1,1]
    for p, residues in sorted(zip(primes,allowed),key=lambda pair:-len(pair[1])):
        split = 0 if counts[0]<=counts[1] else 1
        partial = m//p*pow(m//p,-1,p)
        parts[split].append([((r-r0)*pow(d,-1,p)*partial)%m for r in residues])
        counts[split] *= len(residues)
    left, right = (combinations(part,m) for part in parts)
    right.sort()
    output = Path(args.prefix)
    buffer = array.array("Q")
    number=0
    with output.with_suffix(".bin").open("wb") as target:
        for a in left:
            # a+b may wrap once under reduction modulo m.
            for lo,hi,correction in [(lower_k-a,upper_k-a,0),(m+lower_k-a,m+upper_k-a,m)]:
                first = bisect.bisect_left(right,lo)
                end = bisect.bisect_right(right,hi)
                for b in right[first:end]:
                    n=r0+d*(a+b-correction)
                    assert low<=n<upper
                    buffer.append(n)
                    number+=1
                if len(buffer)>=65536:
                    buffer.tofile(target)
                    buffer=array.array("Q")
        buffer.tofile(target)
    record={"lower":low,"upper":upper,"core_modulus":d,"core_residue":r0,"core":core,
            "additional_allowed_residues":dict(zip(primes,allowed)),"full_modulus":d*m,
            "full_modulus_bits":(d*m).bit_length(),"nominal_distinct_CRT_vectors":math.prod(sizes),
            "left_vectors":counts[0],"right_vectors":counts[1],"actual_interval_representatives":number,
            "core_surviving_even_shifts":len(shifts),"seed":args.seed}
    output.with_suffix(".json").write_text(json.dumps(record,indent=2)+"\n")
    output.with_suffix(".shifts").write_text("\n".join(map(str,shifts))+"\n")
    print(record,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bits",type=int,default=61)
    ap.add_argument("--sizes",default="3,3,5,6,7,8,8,8,8,8")
    ap.add_argument("--seed",type=int,default=396165)
    ap.add_argument("--prefix",required=True)
    run(ap.parse_args())
