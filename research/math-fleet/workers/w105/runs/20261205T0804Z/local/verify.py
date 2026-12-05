"""Verify the bounded-prime local theorem for Sun's four-square equation.

Run python3 verify.py with a C compiler, GMP development files and SymPy.
All inequalities used for the result are compared as rational numbers.
"""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import subprocess

from sympy import factorint, isprime, n_order, primitive_root

DIRECTORY = Path(__file__).resolve().parent
T = 3001
K = 85
FACTOR_LIMIT = 10_000_000


def all_common_primes():
    with TemporaryDirectory(dir=DIRECTORY) as work:
        binary = str(Path(work) / "joint_gcd")
        subprocess.run([os.environ.get("CC", "cc"), "-O2", str(DIRECTORY / "joint_gcd.c"),
                        "-lgmp", "-o", binary], check=True)
        result = subprocess.check_output([binary, str(T), str(FACTOR_LIMIT)], text=True)
    primes = list(map(int, result.split()))
    assert primes == sorted(set(primes)) and all(isprime(p) for p in primes)
    return primes


def fiber_bound(p, H, J):
    """Maximum over a nonzero target and two cosets in the squares subgroup."""
    H, J = sorted((H, J))
    if H == 1:
        return 1
    generator = int(primitive_root(p))
    left = [pow(generator, (p-1)//H * i, p) for i in range(H)]
    class_count = (p-1)//(2*J)
    classes = [-1]*p
    x = 1
    for i in range((p-1)//2):
        classes[x] = i % class_count
        x = x*generator**2 % p
    maximum, target = 0, 1
    for _ in range((p-1)//H):
        hits = {}
        for a in left:
            c = classes[(target-a) % p]
            if c >= 0:
                hits[c] = hits.get(c, 0)+1
                maximum = max(maximum, hits[c])
        target = target*generator % p
    return maximum


def weights(primes):
    groups = defaultdict(list)
    rows = []
    for p in primes:
        if p <= 3 or p % 4 != 3:
            continue
        h, j = int(n_order(9, p)), int(n_order(25**9, p))
        assert max(h,j) <= T and h % 2 and j % 2 and h > 1
        fh, fj = factorint(h), factorint(j)
        q = int(max(set(fh) | set(fj)))
        H, J = q**fh.get(q,0), q**fj.get(q,0)
        maximum = fiber_bound(p,H,J)
        groups[q].append(Fraction(maximum,H*J))
        rows.append((p,h,j,q,H,J,maximum))
    return groups,rows


def lower_densities(groups):
    lower = [Fraction(1)]
    for q,charges in sorted(groups.items()):
        allowed = [Fraction(1)]
        for charge in sorted(charges,reverse=True):
            allowed.append(allowed[-1]-charge)
        assert allowed[-1] > 0, (q,allowed[-1])
        updated = [Fraction(1)]*min(K+1,len(lower)+len(charges))
        for i,old in enumerate(lower):
            for j,extra in enumerate(allowed[:len(updated)-i]):
                updated[i+j] = min(updated[i+j],old*extra)
        lower = updated
    return lower


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt",type=Path)
    args = parser.parse_args()
    primes = all_common_primes()
    groups,rows = weights(primes)
    lower = lower_densities(groups)
    threshold,s = min((i+(T+2)*v,i) for i,v in enumerate(lower))
    assert (threshold,s) == (Fraction(44813683444,523930225),52)
    slack = (threshold-K)/(T+2)
    assert slack > Fraction(K,1_000_000)
    assert prod([3,5,7,11,13,17,19]) > 1_000_000
    receipt = {
        "cutoff": T, "max_unrestricted_primes": K, "prime_trial_limit": FACTOR_LIMIT,
        "remaining_joint_gcd": 1, "largest_common_prime": max(primes),
        "common_primes_all_classes": len(primes), "small_order_inert_primes": len(rows),
        "largest_small_order_inert_prime": max(r[0] for r in rows),
        "order_blocks":len(groups), "largest_block_charge":str(max(map(sum,groups.values()))),
        "least_s_plus_tail_denominator_times_density":str(threshold),
        "minimizing_small_prime_count":s,"lower_bound_before_endpoint_error":str(slack),
        "fiber_table_sha256":sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest(),
        "source_sha256":{f:sha256((DIRECTORY/f).read_bytes()).hexdigest()
                         for f in ["verify.py","joint_gcd.c"]},
        "scope":"Local modular representations for arbitrary n and bounded inert support"
    }
    output=json.dumps(receipt,indent=2)+"\n"
    print(output,end="")
    if args.receipt:
        args.receipt.write_text(output)


if __name__=="__main__":
    main()
