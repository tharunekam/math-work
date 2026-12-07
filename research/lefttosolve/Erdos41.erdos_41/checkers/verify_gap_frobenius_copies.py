"""Construct exact ordinary B3 gap-dilation witnesses from the indicated finite fields."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from math import gcd
import hashlib
import json


def divisors(n):
    d=2
    ans=[]
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:
                n//=d
        d+=1
    return ans+([n] if n>1 else [])


class Field:
    def __init__(self,p,n):
        self.p,self.n=p,n
        powers=[p**j for j in range(n+1)]
        self.powers=powers
        order=p**n-1
        fac=divisors(order)
        def digits(x):
            return [(x//v)%p for v in powers[:-1]]
        for raw in range(1,p**n):
            if raw%p==0:
                continue
            co=digits(raw)
            support=[(i,c) for i,c in enumerate(co) if c]
            def mul(x,y):
                z=[0]*(2*n-1)
                for i,xi in enumerate(x):
                    for j,yj in enumerate(y):
                        z[i+j]+=xi*yj
                for i in range(2*n-2,n-1,-1):
                    for j,c in support:
                        z[i-n+j]-=c*z[i]
                return tuple(t%p for t in z[:n])
            one=(1,)+(0,)*(n-1)
            def xp(k):
                a,b=one,(0,1)+(0,)*(n-2)
                while k:
                    if k&1:
                        a=mul(a,b)
                    b=mul(b,b)
                    k//=2
                return a
            if xp(order)==one and all(xp(order//l)!=one for l in fac):
                break
        else:
            raise AssertionError
        self.co=co
        self.exps=[]
        self.logs={}
        cur=1
        for i in range(order):
            self.exps.append(cur)
            self.logs[cur]=i
            hi=cur//powers[-2]
            cur=p*(cur%powers[-2])
            if hi:
                for j,c in support:
                    old=(cur//powers[j])%p
                    cur+=((old-hi*c)%p-old)*powers[j]
        assert cur==1 and len(self.logs)==order
    def subset(self,q):
        return [0]+self.exps[::len(self.exps)//(q-1)]
    def add(self,x,y):
        return sum(((x//v+y//v)%self.p)*v for v in self.powers[:-1])


def sample(p,k,q,degree,subq):
    n=0
    while p**n<q**degree:
        n+=1
    assert p**n==q**degree
    f=Field(p,n)
    v=q**degree-1 if degree==3 else (q**degree-1)//(q-1)
    base=set(f.subset(q))
    bad=set(base) if degree==3 else set(f.subset(q*q))
    for theta in f.subset(subq):
        if theta in bad:
            continue
        B={f.logs[f.add(theta,a)]%v for a in base}
        if degree==4:
            B.add(0)
        projected={k*b%v for b in B}
        probe=next(iter(projected))
        for old in B:
            c=(probe-old)%v
            if all((u-c)%v in B for u in projected):
                break
        else:
            continue
        blocks={}
        for b in B:
            blocks.setdefault((k*b-c)//v,[]).append(b)
        F=sorted(max(blocks.values(),key=len))
        G={b-a for a,b in combinations(sorted(B),2)}
        EF={b-a for a,b in combinations(F,2)}
        assert all(k*e in G for e in EF)
        sums=[sum(row)%v for row in combinations_with_replacement(B,3)]
        assert len(set(sums))==len(sums)
        assert len(F)*(k+1)>=len(B)
        return dict(k=k,q=q,field_degree=degree,prime_radix=p,polynomial_low=f.co,
                    theta=theta,period=v,translation=c,chart_size=len(B),source_size=len(F),
                    source=F,all_actual_dilated_gaps=len(EF),modular_unique_triples=len(sums))
    raise AssertionError((p,k,q,degree,subq))


if __name__=='__main__':
    examples=[(3,3,27,4,81),(3,9,9,4,6561),(5,5,5,4,625),
              (2,4,16,3,64),(2,8,16,3,8)]
    print(json.dumps(dict(script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          rows=[sample(*x) for x in examples]),indent=2))
