"""Direct, independent row-by-row enumeration of the entire 5,040² index square."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
from verify import log_phi_interval

@lru_cache(None)
def fibonacci(p,t):
    a,b=0,1
    row=[]
    for _ in range(t):
        row.append(a)
        a,b=b,(a+b)%p
    assert (a,b)==(0,1)
    return row

def audit(d,cert):
    ps=list(map(int,d["primes"])); rs=list(map(int,d["residues"]))
    M=int(d["modulus"]); r=int(d["residue"]); T=d["period"]
    assert T==5040 and len(ps)==len(set(ps))==len(rs) and prod(ps)==M
    assert 0<=r<M and r%2==d["parity"] and [r%p for p in ps]==rs
    @lru_cache(None)
    def prime(p):
        if p<200001:
            assert p>1 and all(p%q for q in range(2,isqrt(p)+1))
            return
        rows=cert[str(p)]
        assert len(set(v["prime"] for v in rows))==len(rows)
        assert prod(v["prime"]**v["exponent"] for v in rows)==p-1
        for row in rows:
            q,e,a=(row[k] for k in ("prime","exponent","base"))
            assert 2<=q<p and e>0
            prime(q)
            assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
    for p in ps:prime(p)
    fib2=fibonacci(2,T)
    odd=sum(1<<j for j,x in enumerate(fib2) if x)
    all_bits=(1<<T)-1
    rows=[(all_bits if x else odd) for x in fib2]
    for p,res in zip(ps,rs):
        f=fibonacci(p,T); entries=defaultdict(int)
        for j,y in enumerate(f):entries[y*y%p]|=1<<j
        for i,x in enumerate(f):rows[i]&=~entries[(res-x)%p]
    C=sum(row.bit_count() for row in rows)
    assert C==d["C"]
    # Check selected individual decisions directly modulo M with gcd.
    f=fibonacci(M,T)
    for i in range(0,T,37):
        for j in range(0,T,53):
            expected=(f[i]%2 or f[j]%2) and gcd(r-f[i]-f[j]**2,M)==1
            assert (rows[i]>>j)&1==bool(expected)
    fac=Fraction(M*C,2*T**2*prod(p-1 for p in ps))
    a,b=log_phi_interval()
    low,hi=fac/b**2,fac/a**2; unit=10**9
    lint=low.numerator*unit//low.denominator
    uint=(hi.numerator*unit+hi.denominator-1)//hi.denominator
    assert uint<unit
    return {"T":T,"period_pairs":T*T,"parity":r%2,"M":str(M),"residue":str(r),"C":C,
            "weight":str(fac),"kappa_lower":lint,"kappa_upper":uint,"denominator":unit,
            "verified_prime_nodes":prime.cache_info().currsize}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cert",type=Path);ap.add_argument("seeds",type=Path,nargs="+")
    args=ap.parse_args()
    cert=json.loads(args.cert.read_text())
    records=[]
    for f in args.seeds:
        result=json.loads(f.read_text())
        for key in ("initial","compact"):
            records.append({"variant":key,**audit(result[key],cert)})
    print(json.dumps(records,indent=2))
