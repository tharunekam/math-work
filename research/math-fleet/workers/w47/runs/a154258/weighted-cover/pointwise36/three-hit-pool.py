"""Find every odd prime with a three-point fiber in the height 9e18 Fibonacci sample."""
import argparse
from collections import Counter
from functools import cache
from math import gcd, prod, isqrt
from pathlib import Path
import hashlib
import json
import time

from sympy import factorint

H = 9_000_000_000_000_000_000
SMALL = [p for p in range(2, 48) if all(p % d for d in range(2, isqrt(p)+1))]
PRIMORIAL = prod(SMALL)

def shifts(side):
    fib = [1, 2]
    while fib[-1] < H:
        fib.append(fib[-1] + fib[-2])
    return sorted({s+t*t for s in fib for t in fib
                   if s+t*t <= H and (s|t)&1 and (s+t*t)%2 != side})

def stripped(d):
    while (g := gcd(d, PRIMORIAL)) > 1:
        d //= g
    return d

@cache
def factors(x):
    fs = {int(p):int(e) for p,e in factorint(x).items()}
    assert prod(p**e for p,e in fs.items()) == x
    return fs

@cache
def lucas(p):
    if p == 2: return
    fs = factors(p-1)
    assert all(1 < q < p for q in fs)
    for q in fs:
        lucas(q)
        for a in range(2,p):
            if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1:
                break
        else:
            raise ArithmeticError(f"Could not certify {p} at {q}")

def fibpair(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        u=a*(2*b-a)%p
        v=(a*a+b*b)%p
        a,b=(v,(u+v)%p) if bit=='1' else (u,v)
    return a,b

def period(p):
    if p==5:return 20
    bound=p-1 if pow(5,(p-1)//2,p)==1 else 2*(p+1)
    assert fibpair(bound,p)==(0,1)
    answer=bound
    for q in factors(bound):
        lucas(q)
        while answer%q==0 and fibpair(answer//q,p)==(0,1):
            answer//=q
    assert fibpair(answer,p)==(0,1)
    assert all(fibpair(answer//q,p)!=(0,1) for q in factors(answer))
    return answer

def run(side, folder):
    values=shifts(side)
    assert len(values)==(1813,1853)[side]
    assert values[-1]==(8988619653838762417,8927313863117150826)[side]
    folder.mkdir(parents=True,exist_ok=True)
    ranges=[]
    for lo in range(0,len(values),50):
        hi=min(len(values),lo+50)
        path=folder/f'anchor-{side}-{lo}-{hi}.json'
        if path.exists():
            layer=json.loads(path.read_text())
        else:
            layer=set()
            for i in range(lo,hi):
                diffs=[stripped(y-values[i]) for y in values[i+1:]]
                product=prod(diffs)
                for d in diffs:
                    if d==1: continue
                    shared=gcd(d,(product%(d*d))//d)
                    if shared>1: layer.add(shared)
            layer=sorted(layer)
            path.write_text(json.dumps(layer,separators=(',',':'))+'\n')
        ranges.append(layer)
        if hi%250==0 or hi==len(values):print(side,'audited anchors',hi,len(values),flush=True)
    all_gcds=set().union(*(set(a) for a in ranges))
    candidates=set(SMALL[1:])
    for g in all_gcds:
        candidates.update(factors(g))
    rows=[]
    for p in sorted(candidates):
        lucas(p)
        counts=Counter(v%p for v in values)
        cap=max(counts.values())
        if cap>=3:
            period_p=period(p)
            rows.append([p,cap,period_p])
    assert all(r[0]%2==1 for r in rows)
    out={'height':H,'parity':side,'shifts':len(values),'largest_shift':values[-1],
         'distinct_nontrivial_anchor_gcds':len(all_gcds),'candidate_prime_count':len(candidates),
         'certified_periods':len(rows),'rows_prime_maxhits_period':rows}
    (folder/f'period-pool-{side}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(side,'done',len(rows),'max prime',max(r[0] for r in rows),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('side',type=int,choices=[0,1]);ap.add_argument('folder',type=Path)
    a=ap.parse_args();run(a.side,a.folder)
