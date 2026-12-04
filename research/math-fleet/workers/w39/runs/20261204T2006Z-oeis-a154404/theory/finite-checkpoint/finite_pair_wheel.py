"""Optimize a finite entire Fibonacci-plus-Catalan shift set at a prescribed global height."""

import argparse
import json
import math
import random
from pathlib import Path

import numpy as np

from first_joint_wheel import terms


def prime_list(limit):
    return [p for p in range(2, limit + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]


def run(args):
    rng = random.Random(args.seed)
    nrng = np.random.default_rng(args.seed)
    low, high = 2**args.bits, 2**(args.bits+1)
    fib, cats = terms(high)
    shifts = sorted({f+c for f in fib for c in cats if (f+c)%2 == 0 and f+c <= high-3})
    primes = prime_list(args.prime_limit)[1:]
    modulus = 2 * math.prod(primes)
    arrays = [np.array([z % p for z in shifts]) for p in primes]
    best, best_count = None, len(shifts)+1
    order = list(range(len(primes)))
    print(f"bits={args.bits} modulus={modulus.bit_length()} even shifts={len(shifts)}", flush=True)
    for attempt in range(args.restarts):
        if best is None or attempt%17 == 0:
            current = [rng.randrange(p) for p in primes]
        else:
            current = best.copy()
            for j in rng.sample(order,k=rng.randrange(2, max(3, len(primes)//2))):
                current[j] = rng.randrange(primes[j])
        cover = np.zeros(len(shifts), dtype=np.int16)
        for i, arr in enumerate(arrays):
            cover += arr == current[i]
        for sweep in range(args.sweeps):
            # Small noise breaks ties without replacing exact final validation.
            noise = nrng.uniform(.7,1.3,len(shifts))
            overlap = rng.choice([.003,.01,.03,.1,.2])
            rng.shuffle(order)
            for i in order:
                arr = arrays[i]
                cover -= arr == current[i]
                scores = np.bincount(arr, weights=noise*overlap**cover, minlength=primes[i])
                current[i] = int(scores.argmax())
                cover += arr == current[i]
            count = int(np.count_nonzero(cover == 0))
            if count < best_count:
                best = current.copy()
                best_count = count
                residues = dict(zip(primes, best))
                residues[2] = 1
                r = sum(v * (modulus//p) * pow(modulus//p,-1,p) for p,v in residues.items()) % modulus
                first = low+(r-low)%modulus
                surviving = [z for z,c in zip(shifts,cover) if c==0]
                out = {"lower":str(low),"upper":str(high),"M":str(modulus),"R":str(r),
                       "first_N":str(first),"residues":residues,"distinct_even_shifts":len(shifts),
                       "surviving_shifts":[str(z) for z in surviving],"seed":args.seed}
                Path(args.output).write_text(json.dumps(out)+"\n")
                print(f"attempt={attempt} sweep={sweep} survivors={count}",flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bits", type=int, default=128)
    ap.add_argument("--prime-limit", type=int, default=79)
    ap.add_argument("--restarts", type=int, default=150)
    ap.add_argument("--sweeps", type=int, default=14)
    ap.add_argument("--seed", type=int, default=3913)
    ap.add_argument("--output", required=True)
    run(ap.parse_args())
