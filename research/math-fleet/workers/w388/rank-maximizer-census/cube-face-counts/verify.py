"""Count literal affine cube vertex sets in the two signed permutation layers."""
from fractions import Fraction
from itertools import permutations
from math import factorial
import json
from pathlib import Path

def derangement(m):
    a,b=1,0
    for z in range(2,m+1):
        a,b=b,(z-1)*(a+b)
    return 1 if m==0 else b

def one_layer(k,d):
    def compositions(left,parts):
        if not parts:
            yield left,()
            return
        for m in range(2,left-2*(parts-1)+1):
            for r,more in compositions(left-m,parts-1):
                yield r,(m,)+more
    ordinary=Fraction();crossing=Fraction()
    for r,ms in compositions(k,d):
        term=Fraction(factorial(k)**2,2**d*factorial(d)*factorial(r))
        for m in ms: term*=Fraction(derangement(m),factorial(m))
        ordinary+=term;crossing+=factorial(r)*term
    assert ordinary.denominator==crossing.denominator==1
    return int(ordinary),int(crossing)

def formula(k):
    levels=[one_layer(k,d) for d in range(k//2+2)]
    return [2*v[0]+(levels[i-1][1] if i else 0) for i,v in enumerate(levels)]

def direct(symbols,primes):
    assert len(symbols)==len(set(symbols))==len(primes)
    sums={a+b for i,a in enumerate(symbols) for b in symbols[i:]}
    assert len(sums)==len(symbols)*(len(symbols)+1)//2
    assert all(p>2*(max(symbols)-min(symbols)) for p in primes)
    periods=(11,)+tuple(primes)
    pts=[(sign,)+tuple((x if sign==0 else -x)%p for x,p in zip(perm,primes))
         for sign in [0,1] for perm in permutations(symbols)]
    image={}
    for i,a in enumerate(pts):
        for j,b in enumerate(pts):
            if i==j: continue
            delta=tuple((y-x)%p for x,y,p in zip(a,b,periods))
            image.setdefault(delta,{})[i]=j
    moves=[[] for _ in pts]
    for table in image.values():
        for i in table: moves[i].append(table)
    layer={(i,) for i in range(len(pts))}
    counts=[]
    while layer:
        counts.append(len(layer));extensions=set()
        for c in layer:
            for translate in moves[c[0]]:
                if all(i in translate for i in c):
                    other=tuple(translate[i] for i in c)
                    if not set(c).isdisjoint(other): continue
                    extensions.add(tuple(sorted(c+other)))
        layer=extensions
    return counts

def main():
    cases=[([1,3],[7,11]),([1,3,9],[19,23,29]),([134,153,168,194],[307,311,313,317]),([1,3,9,27,81],[163,167,173,179,181])]
    results=[]
    for h,p in cases:
        actual=direct(h,p);predicted=formula(len(h))
        assert actual==predicted,(actual,predicted)
        results.append(dict(symbols=h,freePrimes=p,orientationModulus=11,direct=actual,formula=predicted))
        print(len(h),actual,flush=True)
    Path(__file__).with_name('census.json').write_text(json.dumps(results,indent=2)+'\n')

if __name__=='__main__': main()
