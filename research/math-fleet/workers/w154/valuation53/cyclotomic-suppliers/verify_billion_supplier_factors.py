"""Verify all residue exclusions and proper factors for the 10^9 supplier cutoff."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import csv

T = 10**9
SHAPES = [(2,1),(4,3)] + [(2**d,2**(d-2)-1) for d in range(3,11)]
HASH = "fea9a4df0ec1dde81953ce200f7f9c3a206096168ea9e1be6184b78670be5d60"

def demand(ok, detail):
    if not ok:
        raise ValueError(detail)

def residue_classes():
    survivors = []
    for s in range(29,1260,30):
        def exclusion(p):
            if 1260%p == 0 and any((2*s+a)%p == 0 and p<2*s+a for a in (1,3)):
                return True
            if pow(4,1260,p)!=1:
                return False
            return any((a*pow(4,s,p)-b)%p==0 for a,b in SHAPES)
        if not any(exclusion(p) for p in (7,17,29,37,113)):
            survivors.append(s)
    demand(survivors == [1259], survivors)

def trial_primes(n):
    flag = bytearray(b"\x01")*(n+1)
    flag[:2] = bytes(2)
    for a in range(2,isqrt(n)+1):
        if flag[a]:
            flag[a*a::a] = bytes((n-a*a)//a+1)
    return [x for x in range(2,n+1) if flag[x]]

def keys():
    ps = trial_primes(isqrt(2*T+3))
    def prime(n):
        for p in ps:
            if p*p > n:
                break
            if n%p==0:
                return n==p
        return n>=2
    out = []
    for q in range(1259,T,1260):
        a = (q,2*q+1,2*q+3)
        # Fermat rejection is followed by unconditional trial division of
        # every survivor, including the base and both proposed exponents.
        if all(pow(2,z-1,z)==1 for z in a) and all(prime(z) for z in a):
            out.append((q,1))
    for q in ps:
        if q*q>=T:
            break
        if q%30 != 29:
            continue
        k,s = 3,q**3
        while q*s<T*T:
            if s%1260 == 1259:
                out.append((q,k))
            k,s = k+2,s*q*q
    return sorted(out)

def main():
    residue_classes()
    data = Path(__file__).with_name("billion-supplier-factors.tsv")
    demand(sha256(data.read_bytes()).hexdigest()==HASH, "table digest")
    with data.open(newline="") as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    demand([(int(r["q"]),int(r["k"])) for r in rows]==keys(), "missing or duplicated candidate")
    counts = Counter()
    for row in rows:
        q,k,j,p = (int(row[x]) for x in ("q","k","form","divisor"))
        s=q**k
        demand(p>1, row)
        if j in (10,11):
            z=2*s+(1 if j==10 else 3)
            demand(p<z and z%p==0, row)
        else:
            demand(0<=j<len(SHAPES), row)
            a,b=SHAPES[j]
            demand(p.bit_length()<2*s and (a*pow(4,s,p)-b)%p==0, row)
        counts[k]+=1
    demand(counts=={1:7355,3:109,9:1},counts)
    print(f"{len(rows)} proper factors verified; counts by k: {dict(sorted(counts.items()))}")
    print("Only 1259 modulo 1260 survives. Both s >= 1000000000 and q*s >= 10^18.")

if __name__=="__main__":
    main()
