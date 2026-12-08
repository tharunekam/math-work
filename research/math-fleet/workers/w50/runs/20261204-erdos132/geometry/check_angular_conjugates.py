"""Recheck the two-frame table by centering each radical trace over its Galois orbit."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from math import gcd,lcm
from pathlib import Path
import argparse,json

from check_real_cyclotomic import factors, phi, real_traces

N=840
D=phi(N)//2
T=real_traces(N)
one=(1,)+(0,)*(D-1)

def multiply(f,g):
    vals=Counter()
    for i,a in f.items():
        for j,b in g.items():
            vals[(i+j)%N]+=a*b
    return {i:a for i,a in vals.items() if a}

def pair(j):
    return dict(Counter([j%N,(-j)%N]))

def vector(terms):
    assert all(terms.get(-i%N,0)==a for i,a in terms.items())
    v=[terms.get(0,0)-terms.get(N//2,0)]+[0]*(D-1)
    for i,a in terms.items():
        if 0<i<N//2:
            v=[x+a*y for x,y in zip(v,T[i])]
    return v

def mobius(n):
    ret=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:return 0
            ret=-ret
    return ret

# Sum of the Galois conjugates of z^t over the full cyclotomic field.
ram=[mobius(N//gcd(N,t))*phi(N)//phi(N//gcd(N,t)) for t in range(N)]

def compute():
    # Explicit positive roots using ordinary chord traces. Each square is
    # also checked in the real subfield before any angular comparison.
    elementary={2:pair(105),3:pair(70),5:{0:1,168:2,672:2},
                7:{30:1,810:1,90:1,750:1,150:-1,690:-1}}
    groups=defaultdict(list)
    constants=set()
    ds=factors(210)
    for d in ds:
        rad={0:1}
        for p,f in elementary.items():
            if d%p==0:rad=multiply(rad,f)
        assert vector(multiply(rad,rad))==[d]+[0]*(D-1)
        for j in range(421):
            n=N//gcd(j,N)
            terms=multiply(rad,pair(j))
            v=vector(terms)
            # Twice the real trace is the full cyclotomic trace.
            total=sum(a*ram[i] for i,a in terms.items())
            centered=[phi(N)*z for z in v]
            centered[0]-=total
            content=reduce(gcd,centered,0)
            if not content:
                assert all(x==0 for x in v[1:])
                constants.add(n)
                continue
            key=tuple(x//content for x in centered)
            groups[key].append((n,d,Fraction(total,content),content))
    shifts=set(constants)
    equal=set()
    pairs=set()
    for orbit in groups.values():
        for n,d,mean,size in orbit:
            for m,e,other,other_size in orbit:
                if mean!=other:
                    shifts.update((n,m))
                    pairs.add(tuple(sorted((n,m))))
                elif (d!=e or size!=other_size) and 60%n==60%m==0:
                    equal.update((n,m))
    orders=sorted(shifts|equal)
    return dict(field_order=N,squarefree_radicals=ds,constant_trace_orders=sorted(constants),
       nonzero_translation_angular_orders=sorted(shifts),zero_translation_nonconstant_orders=sorted(equal),
       translated_pairs_of_nonconstant_orders=list(map(list,sorted(pairs))),union_orders=orders,
       universal_period=lcm(*orders))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--compare',type=Path)
    args=p.parse_args();out=compute()
    if args.compare:assert json.loads(args.compare.read_bytes())==out
    print(json.dumps(out,indent=2))
