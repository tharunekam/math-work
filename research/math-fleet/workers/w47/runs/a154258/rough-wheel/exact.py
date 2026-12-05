"""Compute the exact minimum number of rough eligible residuals over a complete odd-prime wheel."""
import argparse
import hashlib
import itertools
import json
from math import gcd, prod
import numpy as np


def shifts(height,parity):
    f=[0,1]
    while f[-1]<=height:
        f.append(f[-1]+f[-2])
    out={x+y*y for x in f[2:] for y in f[2:]
         if x+y*y<=height and (x%2 or y%2) and (x+y*y)%2!=parity}
    return sorted(out)


def solve(points,primes,parity):
    period=prod(primes)
    counts=np.zeros(period,dtype=np.int32)
    for size in range(len(primes)+1):
        sign=1 if size%2==0 else -1
        for subset in itertools.combinations(primes,size):
            d=prod(subset)
            freq=np.bincount(np.asarray([p%d for p in points],dtype=np.int64),minlength=d)
            counts.reshape(-1,d)[:]+=sign*freq.astype(np.int32)
    assert counts.min()>=0 and counts.max()<=len(points)
    assert int(counts.sum(dtype=np.int64))==len(points)*prod(q-1 for q in primes)
    least=int(counts.min())
    minima=np.flatnonzero(counts==least)
    witness=int(minima[0])
    # A parity-compatible residue representative. Since the wheel is odd, this
    # increases the representative by at most one wheel period.
    base=witness if witness%2==parity else witness+period
    cutoff=points[-1]+3
    if base<cutoff:
        base+=2*period*((cutoff-base+2*period-1)//(2*period))
    assert base>=cutoff and base%2==parity and base%period==witness
    assert sum(gcd(base-s,period)==1 for s in points)==least
    sample=np.random.default_rng(20261205).integers(0,period,size=min(period,128))
    for r in sample:
        assert sum(gcd(int(r)-s,period)==1 for s in points)==int(counts[r])
    return dict(primes=primes,period=period,parity=parity,shift_count=len(points),
                minimum=least,maximum=int(counts.max()),minimizing_classes=len(minima),
                minimizing_residue=witness,least_valid_input_for_chosen_class=base,
                valid_above_or_equal=cutoff,mean_numerator=int(counts.sum(dtype=np.int64)),
                counts_sha256=hashlib.sha256(counts.astype("<i4").tobytes()).hexdigest())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parity",type=int,choices=[0,1])
    a=parser.parse_args()
    primes=[3,5,7,11,13,17,19]
    points=shifts(10**18,a.parity)
    rows=[solve(points,primes[:i],a.parity) for i in range(1,len(primes)+1)]
    print(json.dumps(rows,indent=2))


if __name__=="__main__":
    main()
