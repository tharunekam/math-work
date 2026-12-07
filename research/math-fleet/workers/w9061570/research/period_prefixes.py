"""Search terminal-prime families by enumerating divisors of 10^u-1."""
import argparse
import json
from math import gcd
from pathlib import Path
from sympy import divisors, factorint, isprime


def bounded_divisors(powers, bound):
    vals=[1]
    for p,e in sorted(powers.items()):
        original=vals
        vals=vals.copy()
        t=1
        for _ in range(e):
            t*=p
            if t>bound:
                break
            vals.extend(x*t for x in original if x<=bound//t)
    return vals


def emitted_quotients(F,C,d,u):
    residue=10*C % d
    lengths=[]
    for l in range(1,u+1):
        residue=10*residue % d
        if residue==d-1:
            lengths.append(l)
    if not lengths:
        return None
    period=(lengths[1]-lengths[0]) if len(lengths)>1 else u
    assert pow(10,period,d)==1 and (10*C*pow(10,lengths[0],d)+1)%d==0
    return {"F":F,"C":C,"denominator":d,"period":period,"first_residue":lengths[0]}


def run(stop, limit, prime_limit, output):
    cyclo={}
    factors={}
    seen=set()
    emitted=set()
    with output.open("w",buffering=1) as f:
        for u in range(1,stop+1):
            ds=[int(v) for v in divisors(u)]
            n=10**u-1
            for v in ds[:-1]:
                n//=cyclo[v]
            cyclo[u]=n
            fac=factorint(n,limit=prime_limit)
            usable={}
            for p,ex in fac.items():
                if p<=limit:
                    for prime,e in factorint(p).items():
                        assert prime<=limit<2**64 and isprime(prime)
                        usable[int(prime)]=usable.get(int(prime),0)+int(e)*ex
            factors[u]=usable
            union={}
            for v in ds:
                for p,e in factors[v].items():
                    union[p]=union.get(p,0)+e
            assert all((10**u-1)%p**e==0 for p,e in union.items())
            count=ratio=0
            families=[]
            for d in bounded_divisors(union,limit):
                if d in seen or d<211:
                    continue
                seen.add(d)
                count+=1
                F=d+10
                if isprime(F):
                    continue
                fp=factorint(F)
                if max(fp.values())==1:
                    continue
                C=int("".join(f"{p}{e}" for p,e in sorted(fp.items())))
                if not 10*C<d<=100*C or gcd(10*C,d)!=1:
                    continue
                ratio+=1
                row=emitted_quotients(F,C,d,u)
                if row:
                    assert d not in emitted
                    emitted.add(d)
                    row["ordered_prefix_factors"]=sorted((int(p),e) for p,e in fp.items())
                    families.append(row)
            print(json.dumps({"u":u,"new_denominators":count,"filtered_prefixes":ratio,
                              "families":families,"factor_limit":prime_limit,
                              "denominator_cap":limit},sort_keys=True),file=f)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--max-period",type=int,default=200)
    ap.add_argument("--max-denominator",type=int,default=10**12)
    ap.add_argument("--factor-limit",type=int,default=5000)
    ap.add_argument("--output",type=Path,required=True)
    args=ap.parse_args()
    run(args.max_period,args.max_denominator,args.factor_limit,args.output)
