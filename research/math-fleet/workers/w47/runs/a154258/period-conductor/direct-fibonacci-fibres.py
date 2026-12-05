"""Independent direct Fibonacci-period scan, without cyclotomic arithmetic."""
from collections import Counter
from math import isqrt
from pathlib import Path
import argparse
import json


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def direct(p,q):
    fib=[]
    a,b=0,1
    while True:
        fib.append(a)
        a,b=b,(a+b)%p
        if (a,b)==(0,1):
            break
    t=len(fib)
    if t%q:
        return None
    d=t//q
    assert d%2==0
    plain=[Counter(fib[i::d]) for i in range(d)]
    squared=[Counter(x*x%p for x in fib[i::d]) for i in range(d)]
    # Repeated histograms correspond to whole cosets, so maxima are unchanged.
    ys={tuple(sorted(x.items())) for x in squared}
    out={}
    for parity in (0,1):
        xs={tuple(sorted(x.items())) for x in plain[parity::2]}
        m=0
        for a in xs:
            for b in ys:
                c=Counter()
                for i,v in a:
                    for j,w in b:
                        c[(i+j)%p]+=v*w
                m=max(m,max(c.values()))
        out[str(-5 if parity==0 else 5)]=m
    return out


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('limit',type=int)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    r=json.loads(args.input.read_text())
    result={}
    for p in range(7,args.limit+1):
        if not prime(p):continue
        hit=direct(p,r['q'])
        if hit is None:continue
        for c,m in hit.items():
            expected=r['exact_exceptions'].get(c,{}).get(str(p),4)
            assert (m==expected if m>4 or expected>4 else True),(p,c,m,expected)
        result[p]=hit
    args.output.write_text(json.dumps({'q':r['q'],'all_primes_through':args.limit,'positive_period_cases':result,'all_matching':True},indent=2)+'\n')
    print(r['q'],len(result),'matched',flush=True)
