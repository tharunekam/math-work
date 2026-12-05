"""Remove prime groups by a certified upper bound on each Fibonacci fiber."""
import sys,json
from fractions import Fraction
from math import gcd,lcm,isqrt
from pathlib import Path

def primes(bound):
    return [p for p in range(2,bound+1) if all(p%d for d in range(2,isqrt(p)+1))]

def period(p):
    a,b=0,1
    for k in range(1,6*p+1):
        a,b=b,(a+b)%p
        if (a,b)==(0,1):
            return k
    raise ValueError(p)

def factor(n):
    ans={}
    for p in range(2,isqrt(n)+1):
        if n%p:continue
        k=0
        while n%p==0:n//=p;k+=1
        ans[p]=k
    if n>1:ans[n]=1
    return ans

def build(bound):
    T={q:period(q) for q in primes(bound) if q>2}
    divisors={}
    for q,per in T.items():
        for p,v in factor(per).items():
            for a in range(1,v+1):
                key=p**a
                if 6%key: divisors.setdefault(key,set()).add(q)
    rem=set(T)
    groups=[]
    while True:
        choices=[]
        for key,options in divisors.items():
            cut=rem&options
            if not cut:continue
            L=lcm(6,*(T[q] for q in rem-cut))
            ds=[T[q]//gcd(L,T[q]) for q in cut]
            # A fixed-parity Fibonacci state has at most two positions with the same value.
            cost=sum((Fraction(2,d) for d in ds),Fraction())
            if cost<1:choices.append((max(cut),len(cut),-cost,key,sorted(cut)))
        if not choices:break
        _,_,negcost,key,cut=max(choices)
        groups.append(dict(key=key,primes=cut,cost=str(-negcost)))
        rem.difference_update(cut)
    return dict(bound=bound,prime_count=len(T),groups=groups,core=sorted(rem))

def replay(packet):
    # Direct frequency counts validate the bound without using the algebraic two-position lemma.
    rem=set(primes(packet["bound"]))-{2}
    cycles={}
    for q in rem:
        v=[];a,b=0,1
        while not v or (a,b)!=(0,1):
            v.append(a);a,b=b,(a+b)%q
        cycles[q]=v
    for g in packet['groups']:
        cut=set(g['primes']);assert cut and cut<=rem
        L=lcm(6,*(len(cycles[q]) for q in rem-cut))
        cost=Fraction()
        for q in cut:
            v=cycles[q];h=gcd(len(v),L);d=len(v)//h
            for i in range(h):
                counts={}
                for x in v[i::h]:counts[x]=counts.get(x,0)+1
                assert max(counts.values())<=2
            cost+=Fraction(2,d)
        assert cost==Fraction(g['cost']) and cost<1
        rem-=cut
    assert sorted(rem)==packet['core']
    return len(cycles),len(packet['groups']),len(rem)

if __name__=='__main__':
    bound=int(sys.argv[1])
    case=Path(sys.argv[2]);case.mkdir(parents=True,exist_ok=True)
    data=build(bound)
    (case/'peel.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    (case/'core.txt').write_text(' '.join(map(str,data['core']))+'\n')
    print("odd_primes=%d groups=%d core=%d" % replay(data),flush=True)
