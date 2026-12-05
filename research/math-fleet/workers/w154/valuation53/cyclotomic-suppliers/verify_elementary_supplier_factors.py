"""Verify the complete elementary certificate using prime sieving and modular powers."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import csv

S = 42_133_553
DIGEST = "cf0ddec0bf690596b15654571f003ff71f5b4eed8631608e81a179301dbb116f"
SHAPES = [(2, 1), (4, 3), (8, 1), (16, 3), (32, 7), (64, 15), (128, 31)]
LAST = 22_722_839

def demand(condition, message):
    if not condition:
        raise ValueError(message)

def sieve(n):
    # The i-th byte represents 2*i+1. This uses about 56 MiB at the maximum.
    flag = bytearray(b"\x01") * ((n+1)//2)
    flag[0] = 0
    for p in range(3, isqrt(n)+1, 2):
        if flag[p//2]:
            start = p*p//2
            flag[start::p] = bytes((len(flag)-1-start)//p+1)
    return flag

def verify_last_base():
    s = LAST
    for d, f in [(5,3), (7,5), (9,7), (11,3), (13,157)]:
        demand(1 < f < 2*s+d and (2*s+d)%f == 0, ("terminal",d,f))
    # All odd multipliers 2^k with next binary degree at most 13. For the
    # chain vertices k=1 is the intended next link and is checked at d=8.
    witnesses = {2: [5,17,5,257,5,17], 3: [7,31,127,7], 4: [7,31,83,7],
                 5: [7,31,127], 6: [7,31,127], 7: [7,31], 8: [7,31]}
    for d, factors in witnesses.items():
        exponents = list(range(1 if d==2 else 3, 14-d, 2))
        demand(len(exponents) == len(factors), ("missing jump",d))
        for k, f in zip(exponents, factors):
            offset = 3 if d==2 else 2**(d-2)-1
            r = (2**(d+k)*pow(4,s,f) - 2**k*offset - 1) % f
            demand(r == 0 and 1 < f.bit_length() < 2*s, ("bad jump",d,k,f))
    demand(pow(4,s,58967) == 56088, "last residue")
    demand((512*56088-127)%58967 == 0, "last factor")

def main():
    path = Path(__file__).with_name("elementary-supplier-factors.tsv")
    demand(sha256(path.read_bytes()).hexdigest() == DIGEST, "certificate digest")
    prime = sieve(2*S+3)
    keys = [(q,1) for q in range(29,S,30)
            if prime[q//2] and prime[(2*q+1)//2] and prime[(2*q+3)//2]]
    higher_keys = []
    for q in range(29,isqrt(S)+1,30):
        if not prime[q//2]:
            continue
        k, s = 3, q**3
        while q*s < S*S:
            higher_keys.append((q,k))
            k, s = k+2, s*q*q
    keys = sorted(keys + higher_keys)
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    demand([(int(v["q"]),int(v["k"])) for v in rows] == keys, "incomplete or duplicate keys")
    verify_last_base()
    for row in rows:
        q, k, j, f = [int(row[key]) for key in ("q","k","form","divisor")]
        s = q**k
        demand(f > 1, row)
        if j in (7,8):
            z = 2*s + (1 if j==7 else 3)
            demand(f < z and z%f == 0, row)
        else:
            if j == 9:
                demand((q,k)==(LAST,1), row)
                a,b = 512,127
            else:
                demand(0 <= j < len(SHAPES), row)
                a,b = SHAPES[j]
            demand(f.bit_length() < 2*s, row)
            demand((a*pow(4,s,f) - b)%f == 0, row)
    counts = Counter(k for _, k in keys)
    demand(counts == {1:12590, 3:105, 5:7, 7:2, 9:1}, counts)
    print(f"{len(rows)} proper factors verified; counts by k: {dict(sorted(counts.items()))}")
    print(f"s >= {S:,}; binary valuation >= {2*S*S:,}")

if __name__ == "__main__":
    main()
