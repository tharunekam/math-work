"""Independently replay an entire bounded-period deletion sequence using integer modular histograms."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import importlib.util
from functools import lru_cache
from math import gcd, isqrt, lcm
from pathlib import Path
import json


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("receipt",type=Path)
    p.add_argument("--deletions-only", action="store_true",
                   help="Verify the reduction to the reported core before the separate core search finishes.")
    args=p.parse_args()
    r=json.loads(args.receipt.read_text())
    limit,parity=r["period_upper"],r["parity"]
    if "table" in r:
        name=r["table"]
        assert Path(name).name==name
        table=json.loads((args.receipt.parent/name).read_text())
        verifier=importlib.util.spec_from_file_location("period_table",Path(__file__).with_name("period-table.py"))
        module=importlib.util.module_from_spec(verifier)
        verifier.loader.exec_module(module)
        module.verify(table)
        assert limit<=table["limit"]
        listed=[(int(p),t) for p,t in table["periods"] if t<=limit]
        assert len(listed)==r["prime_count"]
    else:
        listed=[(int(p),t) for p,t in r["prime_periods"]]
    periods=dict(listed)
    assert len(periods)==len(listed)
    fib=[0,1]
    for _ in range(limit):
        fib.append(fib[-1]+fib[-2])
    for prime,period in periods.items():
        assert prime>=3 and prime%2
        if "table" not in r:
            assert all(prime%k for k in range(3,isqrt(prime)+1,2))
        assert period==next(t for t in range(1,limit+1) if fib[t]%prime==0 and fib[t+1]%prime==1)
    for t in range(1,limit+1):
        remaining=gcd(fib[t],fib[t+1]-1)
        for prime in (2,*periods):
            while remaining%prime==0:
                remaining//=prime
        assert remaining==1

    @lru_cache(None)
    def maxhits(prime,period,g):
        classes=[[(fib[s]%prime) for s in range(a,period,g)] for a in range(g)]
        answer=0
        for a,left in enumerate(classes):
            for b,right in enumerate(classes):
                if g%3==0:
                    u,v=a%3!=0,b%3!=0
                    if not(u or v) or (int(u)+int(v))%2==parity:
                        continue
                mult=Counter((x+y*y)%prime for x in left for y in right)
                answer=max(answer,max(mult.values()))
        return Fraction(answer,(period//g)**2)

    active=dict(periods)
    term_count=0
    for layer in r["layers"]:
        q,j=layer["q"],layer["j"]
        group={p:t for p,t in active.items() if t%(q**j)==0}
        assert group and group.keys()=={int(a["p"]) for a in layer["primes"]}
        other={p:t for p,t in active.items() if p not in group}
        stride=lcm(6,*other.values())
        assert stride==int(layer["stride"])
        budget=Fraction(0)
        for a in layer["primes"]:
            prime,t=int(a["p"]),a["period"]
            assert group[prime]==t
            g=gcd(t,stride)
            assert g==a["g"]
            v=maxhits(prime,t,g)
            assert v==Fraction(*map(int,a["reduced_fraction"]))
            budget+=v
            term_count+=1
        assert budget==Fraction(*map(int,layer["cost"])) and budget<1
        active=other
    assert sorted(active)==sorted(map(int,r["core"]))
    if not args.deletions_only:
        assert r["search"]["feasible"] is False
    print(json.dumps(dict(period_upper=limit,parity=parity,primes=len(periods),layers=len(r["layers"]),checked_fiber_bounds=term_count,core=len(active),certified_deletions=True)))
if __name__=="__main__":main()
