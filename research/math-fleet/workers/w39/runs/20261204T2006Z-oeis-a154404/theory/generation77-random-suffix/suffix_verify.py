"""Exact finite regression for the suffix expectation and CRT refilter identities.
Weights are truncated rational singular factors. No asymptotic estimate is tested.
"""
from collections import Counter
from fractions import Fraction
from math import comb, gcd, lcm, prod
import json


def inventory(Y, T, offsets):
    f = [0, 1]
    while len(f) <= Y + 1:
        f.append(f[-1] + f[-2])
    return [(u, s, t, f[s] + comb(2*t,t)//(t+1) - u)
            for u in offsets for t in range(1,T+1) for s in range(2,Y+2)]


def period(q):
    a,b=0,1
    out=[]
    while not out or (a,b)!=(0,1):
        out.append(a); a,b=b,(a+b)%q
    assert max(Counter(out).values())<=4
    return len(out)


def run(Y,T,offsets,m,a,qs,h):
    assert gcd(m,prod(qs))==1 and len(set(qs))==len(qs)
    rows=inventory(Y,T,offsets)
    excluded=sum(z==h for _,_,_,z in rows) if h is not None else 0
    rows=[(u,s,t,z) for u,s,t,z in rows if z!=h]
    def weight(z):
        if h is None: return Fraction(1)
        return prod((Fraction(p-1,p-2) for p in (3,5,7,11,13,17,19) if (h-z)%p==0),start=Fraction(1))
    weights=[weight(z) for _,_,_,z in rows]
    D=lcm(*(w.denominator for w in weights))
    entries=[(z,int(w*D)) for (_,_,_,z),w in zip(rows,weights)]
    if h is not None: assert gcd(a-h,m)==1
    phi=lambda m: prod(p-1 for p in (3,5,7,11,13,17,19,23) if m%p==0)
    initial=[i for i,(z,w) in enumerate(entries) if gcd(a-z,m)==1]
    nodes=[(a,initial)]
    original_mod=m
    rootA=Fraction(m*sum(entries[i][1] for i in initial),phi(m)*Y*D)
    stats=Counter(cases=1,inventory=len(rows),excluded=excluded)
    direct=Fraction(0)
    for i in initial:
        z,w=entries[i]
        factor=prod((Fraction(q,q-1) if (h is not None and (h-z)%q==0) else
                     Fraction(q*(q-2),(q-1)**2) if h is not None else Fraction(1)
                     for q in qs),start=Fraction(1))
        direct+=Fraction(m*w,phi(m)*Y*D)*factor
    for q in qs:
        P=period(q)
        for u in offsets:
            for t in range(1,T+1):
                row=[z%q for uu,s,tt,z in rows if u==uu and t==tt]
                assert max(Counter(row).values(),default=0)<=4*(Y//P+1)
                stats['row_period_checks']+=1
        children=[]
        for r,ids in nodes:
            W=sum(entries[i][1] for i in ids)
            buckets=Counter()
            for i in ids: buckets[entries[i][0]%q]+=entries[i][1]
            digits=[b for b in range(q) if h is None or b!=h%q]
            K=Fraction(m,phi(m)*Y*D)
            A=K*W
            expected=A if h is None else A+K*Fraction(q*buckets[h%q]-W,(q-1)**2)
            sums=0
            for b in digits:
                nxt=r+m*((b-r)*pow(m,-1,q)%q)
                kept=[i for i in ids if entries[i][0]%q!=b]
                childW=sum(entries[i][1] for i in kept)
                assert childW==W-buckets[b]
                # Direct refilter checks do not use the parent survivor list.
                assert kept==[i for i,(z,w) in enumerate(entries) if gcd(nxt-z,m*q)==1]
                assert h is None or gcd(nxt-h,m*q)==1
                children.append((nxt,kept)); sums+=childW
                stats['refilter_entries']+=len(entries)
                stats['edges']+=1
            actual=K*Fraction(q*sums,(q-1)*len(digits))
            assert actual==expected
            stats['conditional_expectations']+=1
        assert len({r for r,_ in children})==len(children)
        nodes=children; m*=q
    Avals=[Fraction(m*sum(entries[i][1] for i in ids),phi(m)*Y*D) for _,ids in nodes]
    mean=sum(Avals,Fraction(0))/len(Avals)
    assert mean==direct
    assert len(nodes)==prod(q if h is None else q-1 for q in qs)
    if h is None: assert mean==rootA
    for k in (2,4,8):
        bad=sum(v>k*mean for v in Avals)
        assert k*bad<=len(Avals)
        stats['markov_checks']+=1
    stats['final_leaves']+=len(nodes)
    stats['direct_product_expectations']+=1
    return dict(stats)


def main():
    total=Counter(); cases=[]
    for Y,T,offsets,m,qs in [(29,2,(0,1),5,(7,11,13)),(43,3,(0,2,19),15,(7,11,13)),(52,3,(0,1,11),35,(11,13,17))]:
        shifts=sorted(set(z for *_,z in inventory(Y,T,offsets)))
        for h in (None,shifts[0],shifts[len(shifts)//3],shifts[-1]):
            a=next(a for a in range(m) if h is None or gcd(a-h,m)==1)
            d=run(Y,T,offsets,m,a,qs,h)
            total.update(d);cases.append(dict(Y=Y,T=T,offsets=offsets,m=m,a=a,suffix=qs,h=h,stats=d))
    print(json.dumps(dict(scope='finite exact arithmetic; truncated weights; not a prime-distribution test',totals=total,cases=cases),indent=2))

if __name__=='__main__':main()
