"""Independent vectorized verification of the spare digit and interval counts.
Run with Python 3.10 or later, NumPy and the accompanying receipt.json.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import numpy as np
import json
from math import prod, gcd, isqrt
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

def digest(seq):
    return sha256(json.dumps(seq,separators=(',',':')).encode()).hexdigest()

data = json.loads(Path("receipt.json").read_text())
rows = {p:order(p) for p in range(7,9240,4) if all(p%d for d in range(2,isqrt(p)+1))}
assert len(rows)==575 and digest(list(rows.items()))==data['rowsSHA256']
N,L = 1421472473796375, 210000000000000
axes = (81,25,7,11,13)
stride=prod(axes)
covered = {p for p,m in rows.items() if stride%m==0}
assert stride==2027025 and len(covered)==48
pure = {p for p in covered if len(factors(rows[p]))==1}
free = [a-sum(a//rows[p] for p in pure if a%rows[p]==0) for a in axes]
assert free==[44,18,6,8,13]
# Per-axis upper capacities, expressed as actual normalized probabilities.
penalty = sum(prod(min(Fraction(1),Fraction(a//gcd(a,rows[p]),b))
                   for a,b in zip(axes,free)) for p in covered-pure)
classes = prod(free)*(1-penalty)
assert classes==735
classes=int(classes)
assert [v["q"] for v in data["lifts"]]==[3,5,7,17,19,23,29,31]
for v in data["lifts"]:
    q=v["q"]
    nxt=q*stride
    auto={p for p,m in rows.items() if nxt%m==0}-covered
    assert sorted(auto)==v["ordinary"] and v["modulus"]==str(nxt)
    for p in v["ordinary"]+v["spare"]:
        assert p not in covered
        m=rows[p]
        b=m if p in auto else q
        assert m%b==0 and nxt%b==0
        assert len({j*stride%b for j in range(q)})==q
        if p not in auto:
            assert N%m
        covered.add(p)
    left=q-len(auto)-len(v["spare"])
    assert left>0 and v["left"]==left
    classes*=left
    stride=nxt
assert (stride,classes,len(covered))==(N,95550,153)
freq=Counter(max(factors(m//gcd(m,N))) for p,m in rows.items() if p not in covered)
groups=sorted(freq.items(),key=lambda t:(-Fraction(t[1]**2,t[0]**3),t[0]))
assert len(groups)==222 and sum(freq.values())==422
claim=data["paddedTail"]
assert digest(groups)==claim["groupsSHA256"]
assert L==int(claim['L']) and N==int(data['N'])
grid=[0,1]
while grid[-1]<L:
    grid.append(min(L,grid[-1]+max(1,grid[-1]//1024)))
assert len(grid)==28301
assert 4*L < 2**63
n=np.array(grid,dtype=np.int64)
lo=hi=n
trace=[]
for q,k in groups:
    assert 0<k<q
    d,r=np.divmod(n,q)
    i=np.searchsorted(n,d,side="right")-1
    s=d-n[i]
    t=n[i+1]-d-1
    assert np.all((s>=0)&(t>=0))
    # Every argument x, x+1 uses the same bracketing pair.
    def gaps(x):
        j=np.searchsorted(n,x,side="right")-1
        assert np.all((n[j]<=x)&(x+1<=n[j+1]))
        ll=np.maximum(lo[j],lo[j+1]-n[j+1]+x)
        ul=np.minimum(hi[j+1],hi[j]-n[j]+x)
        lh=np.maximum(lo[j],lo[j+1]-n[j+1]+x+1)
        uh=np.minimum(hi[j+1],hi[j]-n[j]+x+1)
        return ll,ul,lh,uh
    l0,u0,l1,u1=gaps(s)
    l2,u2,l3,u3=gaps(t)
    a=np.maximum(lo[i]+l0,lo[i+1]-u3)
    b=np.maximum(lo[i]+l1,lo[i+1]-u2)
    A=np.minimum(hi[i]+u0,hi[i+1]-l3)
    B=np.minimum(hi[i]+u1,hi[i+1]-l2)
    assert np.all((0<=a)&(a<=A)&(A<=d)&(a<=b)&(b<=B)&(A<=B)&(B<=d+1))
    def sides(h):
        short_max=np.minimum(h,q-r)
        long_max=np.minimum(h,r)
        return (short_max*a+(h-short_max)*b,(h-long_max)*A+long_max*B)
    lb,ub=sides(k)
    lg,ug=sides(q-k)
    lo,hi=np.maximum(lg,lo-ub),np.minimum(ug,hi-lb)
    assert np.all((0<=lo)&(lo<=hi)&(hi<=n))
    trace.append([q,k,str(lo[-1]),str(hi[-1])])
assert digest(trace)==claim["stageBoundsAtLSHA256"]
assert int(lo[-1])==int(claim["lower"])==2806895499
assert int(hi[-1])==int(claim["upper"])==5679330309703
W=N*L
D=classes*int(lo[-1])
assert W==int(data["W"])<10**30 and D==int(data["survivorsInEveryWindowAtLeast"])
J=16*((W+1)//211)
out=dict(rows=575,charged=len(covered),groups=len(groups),samples=len(n),
         trace_sha256=digest(trace),W=str(W),D=str(D),J=str(J),
         t1_two=str(2*J*(D-675)),t1_nine=str(9*J*(D-675)))
print(json.dumps(out,indent=2))
