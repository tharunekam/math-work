from math import gcd, prod
from itertools import product
from functools import lru_cache
W=360360
M=2*17*W
P=((2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1))
assert prod(p**a for p,a in P)==M

def val(x,p,a):
    # truncated valuation, valid also at zero
    e=0
    while e<a and x%p==0:
        e+=1;x//=p
    return e

@lru_cache(None)
def tau_divisor(d):
    return prod(val(d,p,a)+1 for p,a in P)

@lru_cache(None)
def partitions(t,lo=2):
    if t==1:return ((),)
    return tuple((d-1,)+tail for d in range(lo,t+1) if t%d==0 for tail in partitions(t//d,d))

@lru_cache(None)
def assign(exps, forced):
    if not forced:return (((),exps),)
    p,a,v=forced[0]
    out=[]
    for e in sorted(set(exps)):
        if (v<a and e!=v) or (v==a and e<a):continue
        rem=list(exps);rem.remove(e)
        for a2,unassigned in assign(tuple(rem),forced[1:]):
            out.append((((p,e),)+a2,unassigned))
    return tuple(out)

@lru_cache(None)
def unit_products(mod,exps):
    units=tuple(x for x in range(mod) if gcd(x,mod)==1)
    reach={1:()}
    for e in exps:
        nex={}
        for x,rs in reach.items():
            for u in units:nex.setdefault(x*pow(u,e,mod)%mod,rs+(u,))
        reach=nex
    return reach

def eq_patterns(k,t,threshold):
    # r is required to be W*t-k modulo M
    R=(W*t-k)%M
    forced=tuple((p,a,val(R,p,a)) for p,a in P if R%p==0)
    out=[]
    for exps in partitions(k+2):
        for pe,free in assign(exps,forced):
            if not free and prod(p**e for p,e in pe)+k<=threshold:continue
            witness=[]
            for p,a in P:
                mod=p**a
                fixed=prod(pow(q,e,mod) for q,e in pe)%mod
                opts=unit_products(mod,free)
                match=next(((v,rs) for v,rs in sorted(opts.items()) if fixed*v%mod==R%mod),None)
                if match is None:break
                witness.append((mod,match[1]))
            else:out.append((pe,free,witness))
    return out

def local_constraints():
    result={};threshold=0
    for t in range(34):
        ties=[];bad=[]
        for j in range(1,2*tau_divisor(M)-1):
            d=gcd(W*t-j,M); L=2*tau_divisor(d)
            if L>=j+2:
                threshold=max(threshold,d*d+j)
                (ties if L==j+2 else bad).append((j,d,L))
        result[t]=(ties,bad)
    # valid previously proved mod17 thresholds also needed
    threshold=max(threshold,75168930)
    return result,threshold

def main():
    local,H=local_constraints()
    print('M',M,'tau(M)',tau_divisor(M),'H',H)
    print('surviving wheel multiplier residues and ties')
    for t,(ties,bad) in local.items():
        if not bad:print(t, W*t%17, W*t%16,[j for j,d,L in ties])
    print('gap\tlocal congruence equality allowed t mod34 (incl ties and equal-shift mod17 cofactor restrictions)')
    for k in range(2,66,2):
        possible=[]
        for t,(ties,bad) in local.items():
            if bad or any(j>k for j,d,L in ties):continue
            if (W*t%17,k) in [(11,28),(16,16)]:continue
            if eq_patterns(k,t,H):possible.append(t)
        print(k,possible)
if __name__=='__main__':main()
