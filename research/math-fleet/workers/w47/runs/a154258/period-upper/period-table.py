"""Build and certify all odd primes with Fibonacci state periods up to a specified limit."""
import argparse
from functools import cache
import json
from math import gcd, isqrt, prod
from pathlib import Path

def fibonacci(limit):
    fib=[0,1]
    for _ in range(limit):
        fib.append(fib[-1]+fib[-2])
    return fib

def build(limit):
    from sympy import factorint
    fib=fibonacci(limit)
    periods={}
    cert={}
    def certify(p):
        if p<100000 or str(p) in cert:
            return
        factors={int(q):int(e) for q,e in factorint(p-1).items()}
        evidence=[]
        for q,e in sorted(factors.items()):
            certify(q)
            a=2
            while pow(a,p-1,p)!=1 or gcd(pow(a,(p-1)//q,p)-1,p)!=1:
                a+=1
            evidence.append([str(q),e,str(a)])
        cert[str(p)]=evidence
    for t in range(1,limit+1):
        remaining=gcd(fib[t],fib[t+1]-1)
        for p in (2,*periods):
            while remaining%p==0:
                remaining//=p
        if remaining==1:
            continue
        for p in factorint(remaining):
            p=int(p)
            certify(p)
            periods[p]=t
    return {"limit":limit,"periods":[[str(p),t] for p,t in sorted(periods.items())],"lucas":cert}

def verify(table):
    limit=table["limit"];fib=fibonacci(limit)
    periods={int(p):t for p,t in table["periods"]}
    assert len(periods)==len(table["periods"])
    @cache
    def prime(p):
        if p<100000:
            assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
            return
        ev=[(int(q),e,int(a)) for q,e,a in table["lucas"][str(p)]]
        assert len({q for q,e,a in ev})==len(ev)
        assert prod(q**e for q,e,a in ev)==p-1
        for q,e,a in ev:
            assert 2<=q<p and e>=1 and 2<=a<p
            prime(q)
            assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
    for p,t in periods.items():
        prime(p)
        assert p%2 and t==next(d for d in range(1,limit+1) if fib[d]%p==0 and fib[d+1]%p==1)
    for t in range(1,limit+1):
        g=gcd(fib[t],fib[t+1]-1)
        for p in (2,*periods):
            while g%p==0:g//=p
        assert g==1
    return len(periods)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path)
    parser.add_argument("--build",type=int)
    args=parser.parse_args()
    if args.build is not None:
        assert 2<=args.build<=600
        result=build(args.build)
        verify(result)
        args.table.write_text(json.dumps(result,indent=2)+"\n")
    result=json.loads(args.table.read_text())
    print(json.dumps(dict(limit=result["limit"],certified_primes=verify(result),lucas_nodes=len(result["lucas"]))))
