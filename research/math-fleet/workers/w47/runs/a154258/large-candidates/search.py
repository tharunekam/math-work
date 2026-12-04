"""Search specified large candidates. Screening a probable prime never suffices for a witness."""
import argparse
from functools import lru_cache
from math import gcd, isqrt
import json
from pathlib import Path
from sympy import isprime, primerange, factorint
from verify import check

small_primes=list(primerange(2,24000))

@lru_cache(None)
def certify(p):
    if not isprime(p):
        return None
    if p<100_000:
        return "trial"
    rem=p-1
    factors=[]
    for q in small_primes:
        if q*q>rem:
            break
        if rem%q: continue
        e=0
        while rem%q==0:
            rem//=q
            e+=1
        factors.append((q,e))
    if rem>1:
        if isprime(rem):
            factors.append((rem,1))
        elif rem < 10**28:
            factors.extend((int(q),int(e)) for q,e in factorint(rem).items())
        else:
            try:
                discovered=factorint(rem,limit=4000)
            except ValueError:
                discovered={}
            factors.extend((int(q),int(e)) for q,e in discovered.items() if isprime(q))
    F=1
    answer=[]
    for q,e in sorted(factors,reverse=True):
        if certify(q) is None: continue
        a=next((a for a in range(2,65)
                if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1),None)
        if a is None: return None
        F*=q**e
        answer.append((q,e,a))
        if F*F>p:
            return answer
    return None

def solve(n):
    fib=[0,1]
    while fib[-1]<=n:
        fib.append(sum(fib[-2:]))
    for t,y in enumerate(fib[2:],2):
        if y*y>n-3: break
        for s,x in enumerate(fib[2:],2):
            p=n-x-y*y
            if p<3: break
            if p%2==0 or not (x%2 or y%2): continue
            if certify(p) is not None:
                return dict(n=n,p=p,s=s,t=t)
    raise RuntimeError(f"requires full residual audit: {n}")

def build(thresholds,classes):
    M=classes["modulus"]
    ns=sorted({lower+(row["r"]+toggle*(M//2)-lower)%M for lower in thresholds
               for row in classes["classes"] for toggle in (0,1)})
    rows=[solve(n) for n in ns]
    proofs={}
    def add(p):
        if str(p) in proofs: return
        v=certify(p)
        assert v is not None
        proofs[str(p)]=v
        if v!="trial":
            for q,e,a in v:
                add(q)
    for row in rows: add(row["p"])
    return dict(thresholds=thresholds,witnesses=rows,certificates=proofs)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("decimal_exponents",nargs="+",type=int)
    args=p.parse_args()
    base=Path(__file__).resolve().parent
    classes=json.loads((base/"../crt-search/classes.json").read_text())
    data=build([10**k for k in args.decimal_exponents],classes)
    inputs,primes=check(data,classes)
    (base/"witnesses.json").write_text(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n")
    print(f"independently_checked_inputs={inputs} certified_prime_nodes={primes}")
