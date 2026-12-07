from collections import Counter
from functools import lru_cache
from math import gcd, log2
from sys import argv

reverse = '--reverse' in argv
R = {i for i in range(210) if gcd(210, i) == 1}

@lru_cache(None)
def arrivals(offsets):
    if reverse:
        return [tuple(d for d in offsets if all((r-d+k)%210 not in R for k in offsets if k<d)) for r in sorted(R)]
    bins = {r:[] for r in sorted(R)}
    for j in range(210):
        d = next((d for d in offsets if (j+d)%210 in R), None)
        if d is not None: bins[(j+d)%210].append(d)
    return [tuple(sorted(b)) for b in bins.values()]

@lru_cache(None)
def peak(weights):
    if reverse:
        sums=[0]
        for w in weights: sums += [s+w for s in sums]
        return max(Counter(sums).values())
    counts={0:1}
    for w in weights:
        nxt=counts.copy()
        for k,v in counts.items(): nxt[k+w]=nxt.get(k+w,0)+v
        counts=nxt
    return max(counts.values())

def score(coeffs):
    groups=arrivals(tuple(i for i,w in enumerate(coeffs) if w))
    captured=sum(map(len,groups)); m=1
    for b in groups: m*=peak(tuple(sorted(abs(coeffs[i]) for i in b)))
    return (1<<captured),m

def worse(a,b): return a[0]*b[1]<b[0]*a[1]
def reciprocal(a):
    u=[1]
    for n in range(1,len(a)): u.append(-sum(a[i]*u[n-i] for i in range(1,n+1)))
    return u

# With a1=+, paired coefficients force A=(1+x)E(x^2) and rough ghost 1.
# Test all possible flattened targets through 43 with this rough ghost.
H=43
den=[1]+[0]*H
for w in range(1,10):
    for i in range(H,w-1,-1): den[i]^=den[i-w]
support=[1]
for n in range(1,H+1):
    support.append(sum(den[i]*support[n-i] for i in range(1,n+1))%2)
if reverse:
    # Determine ghosts from a candidate C explicitly by xC'=g*C.
    front=[([1],[0])]
    best=0
    for n in range(1,H+1):
        following=[]
        for c,g in front:
            for cn in ((-1,1) if support[n] else (0,)):
                gn=n*cn-sum(g[j]*c[n-j] for j in range(1,n))
                if n%210 in R and gn!=1: continue
                following.append((c+[cn],g+[gn]))
        if not following: break
        best=n;front=following
else:
    # Euler factors freely eliminate all nonrough coefficients.
    f=[0]*(H+1);f[0]=f[1]=1;best=0;front=[f]
    for n in range(1,H+1):
        nxt=[]
        for v in front:
            for cn in ((-1,1) if support[n] else (0,)):
                b=cn-v[n]
                if n%210 in R and b: continue
                nxt.append([v[j]+(b*v[j-n] if j>=n else 0) for j in range(H+1)])
        if not nxt: break
        best=n;front=nxt
assert best==42
print('Paired jet maximum feasible degree:',best)

exception=[]
for d in range(2,44):
    for last in (-2,-4):
        c=[1,-1]+[0]*(d-2)+[2,last]
        s=score(c)
        if s[0]<s[1]*(1<<66): exception.append((d,last))
assert set(exception)=={(30,-2),(30,-4),(42,-2)}
print('Basic reciprocal jets failing 66 bits:',exception)
for last in (-2,-4):
    worst=None;valid=0;winner=None
    for mask in range(1<<12):
        a=[1]*30+[-1,-3-last]+[1-2*(mask>>j&1) for j in range(12)]
        if all(a[2*j]==a[2*j+1] for j in range(22)): continue
        u=reciprocal(a)
        assert u[30:32]==[2,last]
        result=score(u)
        if worst is None or worse(result,worst): worst=result;winner=mask
        valid+=1
    print('d=30, u31',last,'unpaired',valid,'minimum exact gain factor',worst[0]//gcd(*worst),worst[1]//gcd(*worst),'min mask',winner)
    assert worst[0]>=worst[1]*(1<<66)
# The parity support of the target has 4860 ones per period of 10080.
# Compute a formal reciprocal to two periods by linear recurrence.
period=10080
d=[1]
for w in range(1,10):
    d += [0]*w
    for j in range(len(d)-1,w-1,-1): d[j]^=d[j-w]
ix=[j for j in range(1,len(d)) if d[j]]
if reverse:
    den=sum(c<<j for j,c in enumerate(d))
    rem=1|(1<<period);quot=0
    while rem and rem.bit_length()>=den.bit_length():
        shift=rem.bit_length()-den.bit_length()
        rem^=den<<shift;quot|=1<<shift
    assert rem==0 and quot.bit_count()==4860
else:
    seq=[1]
    for n in range(1,2*period): seq.append(sum(seq[n-j] for j in ix if n>=j)%2)
    assert seq[:period]==seq[period:] and sum(seq[:period])==4860
print('Universal bits per wheel: 66. Target ones per 10080: 4860.')
