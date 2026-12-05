"""Certify all full Fibonacci-square row covers by three arbitrary distinct odd primes."""
from itertools import combinations
from functools import reduce
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json

def odd_part(x):
    x=abs(x)
    while x and x%2==0: x//=2
    return x

def two_impossible(indices,fib):
    xs=[fib[t]**2 for t in indices]
    for mask in range(1,1<<len(xs),2):
        parts=[[x for i,x in enumerate(xs) if (mask>>i)&1==b] for b in (0,1)]
        g=[odd_part(reduce(gcd,(v-z[0] for v in z),0)) for z in parts]
        if 1 in g: continue
        for n in g:
            assert n>1
            while n%3==0: n//=3
            assert n==1

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def period(p):
    a,b,k=0,1,0
    while True:
        a,b=b,(a+b)%p
        k+=1
        if (a,b)==(0,1): return k

def verify(record):
    e=record["e"]
    fib=[0,1]
    for _ in range(300): fib.append(fib[-1]+fib[-2])
    sizes=[record["A"],record["B"]]
    assert set(sizes[0]).isdisjoint(sizes[1])
    assert all((fib[i]**2+1)%2==e and i>=2 for group in sizes for i in group)
    for group in sizes: two_impossible(group,fib)
    factors={}
    columns=set()
    for i,j,minus,plus in record["products"]:
        assert (i,j) not in factors and minus and plus
        assert prod(minus)==abs(fib[i]-fib[j]) and prod(plus)==fib[i]+fib[j]
        factors[i,j]=minus+plus
        columns.update((p,fib[i]**2%p) for p in minus+plus if p!=2)
    assert set(factors)=={(i,j) for i in sizes[0] for j in sizes[1]}
    assert all(prime(p) for p in {q for qs in factors.values() for q in qs})
    assert columns==set(map(tuple,record["candidates"]))
    indices=record["indices"]
    assert indices==[t for t in range(2,len(fib)) if (fib[t]**2+1)%2==e][:len(indices)]
    masks={c:sum(1<<j for j,t in enumerate(indices) if fib[t]**2%c[0]==c[1]) for c in columns}
    full=(1<<len(indices))-1
    surviving=set()
    latest=0
    for cs in combinations(sorted(columns),3):
        if len({p for p,_ in cs})<3: continue
        miss=full^(masks[cs[0]]|masks[cs[1]]|masks[cs[2]])
        if miss:
            latest=max(latest,(miss&-miss).bit_length())
        else:
            surviving.add(cs)
    listed={tuple(map(tuple,z["primeClasses"])) for z in record["full"]}
    assert surviving==listed and len(listed)==(4 if e==0 else 14)
    last=max(indices.index(max(sizes[0]+sizes[1]))+1,latest)
    assert indices[last-1]==record["exactPrefix"]["lastIndex"]==(28 if e==0 else 108)
    for z in record["full"]:
        tr=z["primeClasses"]
        m=2*prod(p for p,c in tr)
        a=z["r"]
        assert 0<=a<m==z["m"] and a%2==e and all(a%p==c for p,c in tr)
        T=lcm(3,*(period(p) for p,c in tr))
        assert z["T"]==T and (fib[T]%m,fib[T+1]%m)==(0,1)
        for t in range(T):
            x=fib[t]**2
            if (x+1)%2==e:
                assert any(x%p==c for p,c in tr)
            for p in [2]+[p for p,c in tr]:
                assert (x+p)%m!=a
    print("parity",e,"candidate prime classes",len(columns),"full triples",len(listed),"sharp last index",indices[last-1])

if __name__=="__main__":
    rows=json.loads(Path(__file__).with_name("all-minimal-covers.json").read_text())
    for row in rows: verify(row)
