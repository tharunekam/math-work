"""Independent carryless replay of the finite part and the smooth degree-31 place."""
from pathlib import Path
import csv
from math import isqrt


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a,b):
    while b:
        a,b=b,remainder(a,b)
    return a


def test(poly, m, rows):
    q=1<<m
    def mult(a,b):
        out=0
        while b:
            if b & 1: out ^= a
            b >>= 1
            a <<= 1
            if a & q: a ^= poly
        return out
    # Irreducibility by the binary polynomial gcd criterion, every degree up to m/2.
    x=2
    for j in range(1,m+1):
        x=mult(x,x)
        if j<=m//2: assert gcd(poly,x^2)==1
    assert x==2 and poly.bit_length()==m+1 and (m%2)==1
    def times(x,y):
        a,b=x%q,x//q
        c,d=y%q,y//q
        r=mult(b,d)
        return (mult(a,c)^r) | ((mult(a,d)^mult(b,c)^r)<<m)
    def exp(x,n):
        if not n:return 1
        y=exp(times(x,x),n//2)
        return times(y,x) if n%2 else y
    for row in rows:
        b=int(row["output"])
        ys=[int(row[k]) for k in ("x0","x1","x2")]
        six={x^i for x in ys for i in [0,1]}
        assert len(six)==6 and min(six)>=0 and max(six)<q*q
        assert 0<b<q*q and b//q!=0
        for x in six:
            assert exp(x,2*q-3)^exp(x^1,2*q-3)==b
        if m==31:
            assert b//q==1
            assert len({x//q for x in ys})==3 and all(x//q for x in ys)
            for x in ys:
                y=exp(x,q)
                assert x not in (0,1) and times(x,x)!=y and times(y,y)!=x
    return exp


base=Path(__file__).with_name("slope5-witnesses.csv")
rows=list(csv.DictReader(base.open()))
small={m for m in range(5,69,2) if all(m%i for i in range(2,int(m**0.5)+1))}|{9,27}
assert {int(row["p"]) for row in rows}==small and len(rows)==len(small)
for row in rows:test(int(row["polynomial"]),int(row["p"]),[row])
for m in range(5,69,2):
    assert any(m%s==0 and (m//s)%2 for s in small)
E=test(11,3,[])
count=[0]*64
for x in range(64):count[E(x,13)^E(x^1,13)]+=1
assert max(count)==4
degree=7**6
q=1<<69
twogenus=(degree-1)*(degree-2)
conservative=q+1-twogenus*(isqrt(q)+1)
assert conservative==254016416311192627713 and conservative>7*degree
print(f"{len(rows)} six-input certificates verified; degree-31 place smooth; m=3 maximum 4; all odd m=5..67 covered")
