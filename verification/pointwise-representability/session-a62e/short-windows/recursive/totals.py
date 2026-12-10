"""Check both arithmetic traces and the two fixed-input counting corollaries."""
import json
from math import prod, gcd, lcm, isqrt
from pathlib import Path

def factors(n):
    out = {}
    d = 2
    while d*d <= n:
        while n%d == 0:
            out[d] = out.get(d,0)+1
            n //= d
        d += 1
    if n > 1:
        out[n] = 1
    return out

def order(p):
    m = (p-1)//2
    for q in factors(m):
        while m%q == 0 and pow(9,m//q,p) == 1:
            m //= q
    assert pow(9,m,p) == 1 and all(pow(9,m//q,p) != 1 for q in factors(m))
    return m

# Reproduce the 91c7b2 radices. The base guarantee of 735 and the
# interpretation for every assignment come from the separate proofs.
orders = [order(p) for p in range(7,9240,4) if all(p%d for d in range(2,isqrt(p)+1))]
assert len(orders)==575
P = lcm(*orders)
levels = {}
for m in orders:
    for q,e in factors(m).items():
        levels[q] = max(levels.get(q,0),e)
left = orders[:]
steps = []
while True:
    opts = [(q,e,sum(m%q**e==0 for m in left)) for q,e in levels.items()]
    good = [(q,e,k) for q,e,k in opts if k<q]
    if not good:
        break
    q,e,k = max(good)
    left = [m for m in left if m%q**e]
    steps.append((q,e,k))
    if e==1:
        del levels[q]
    else:
        levels[q] -= 1
assert len(steps)==231 and len(left)==48 and lcm(*left)==2027025
assert P==2027025*prod(q for q,_,_ in steps)
R = 735*prod(q-k for q,_,k in steps)
assert R>0

py = json.loads(Path("vector-result.json").read_text())
cpp = json.loads(Path("cpp-result.json").read_text())
assert py.pop("width")==py["N"]*py["L"] and py==cpp
assert py["N"]==137561852302875 and py["L"]==40000000000000000
assert len(py["trace"])==222 and py["trace"][-1][2]>0

def claim(N,L,good):
    assert P%N==0
    B=P//N
    H=(R+B-1)//B
    assert (H-1)*B<R<=H*B
    D=good*H
    W=L*N
    assert W<=P and D>=676
    J=16*((W+1)//211)
    return {k:str(v) for k,v in dict(stride=N,lifts=L,good_per_residue=good,
        projected_residues=H,rows=D,width=W,t1_blocks=J,t1_good_rows_per_column=D-675,
        t1_two=2*J*(D-675),t1_nine=9*J*(D-675),ratio_floor=P//W).items()}

N=573171395685885557165269008507645730451077875
qs=[m//gcd(m,N) for m in orders if N%m]
assert len(qs)==307
assert sum((5501//q)+1 for q in qs)==5501
assert sum((39999//q)+1 for q in qs)==39137
print(json.dumps(dict(optimized_ceiling_sum=claim(N,5502,1),
                     recursive=claim(py["N"],py["L"],py["trace"][-1][2])),indent=2))
