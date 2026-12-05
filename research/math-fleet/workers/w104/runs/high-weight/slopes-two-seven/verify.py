"""Replay the two six-input families by direct power evaluation only."""
import csv
from collections import Counter
from math import isqrt
from pathlib import Path

def remainder(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:
        a,b=b,remainder(a,b)
    return a

def field(m,modulus):
    q=1<<m
    assert m%2 and modulus.bit_length()==m+1
    def mul(a,b):
        y=0
        while b:
            if b&1:y^=a
            a<<=1
            b>>=1
            if a&q:a^=modulus
        return y
    t=2
    for j in range(1,m+1):
        t=mul(t,t)
        if j<=m//2:assert gcd(t^2,modulus)==1
    assert t==2
    def product(x,y):
        a,b=x%q,x//q
        c,d=y%q,y//q
        bd=mul(b,d)
        return (mul(a,c)^bd) | ((mul(a,d)^mul(b,c)^bd)<<m)
    def power(x,e):
        acc=1
        while e:
            if e&1:acc=product(acc,x)
            x=product(x,x)
            e>>=1
        return acc
    return power

rows=list(csv.DictReader(Path(__file__).with_name('witnesses.csv').open()))
for slope,start,large,anchor,degree in ((2,7,69,23,7),(7,5,77,47,9)):
    subset=[r for r in rows if int(r['slope'])==slope]
    degrees=[int(r['m']) for r in subset]
    assert len(degrees)==len(set(degrees)) and anchor in degrees
    assert all(any(m%p==0 and (m//p)%2 for p in degrees) for m in range(start,large,2))
    for row in subset:
        m=int(row['m']);q=1<<m
        power=field(m,int(row['modulus']))
        b=int(row['output'])
        xs=[int(row[x]) for x in ('x0','x1','x2')]
        six={x^i for x in xs for i in (0,1)}
        assert len(six)==6 and 0<=min(six)<=max(six)<q*q and q<=b<q*q
        for x in six:
            d=q-3 if slope==2 else 3*q-4
            assert power(x,d)^power(x^1,d)==b
        if m==anchor:
            assert b//q==1 and len({x//q for x in xs})==3 and all(x//q for x in xs)
            if slope==7:
                assert all(power(x,2)!=power(x,q) and power(x,2*q)!=x for x in xs)
    delta=degree**6
    q=1<<large
    lower=q+1-(delta-1)*(delta-2)*(isqrt(q)+1)
    assert lower>7*delta
    print(f'Slope {slope}: {len(degrees)} certificates; degree-{anchor} smooth point; odd m={start}..{large-2} covered. Normalization bound at m={large}: {lower}.')
for m,modulus in ((3,11),(5,37)):
    power=field(m,modulus);q=1<<m
    counts=Counter(power(x,q-3)^power(x^1,q-3) for x in range(q*q))
    assert max(counts.values())==4
    print(f'Slope 2, odd half-degree {m}: complete census maximum 4.')
