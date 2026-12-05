"""Verify the one-digit construction using exact decimal strings and enumerate its preimages."""
from math import isqrt

def tri(n):
    return n*(n+1)//2

def difference(m):
    text=str(m)
    return int("".join(str(abs(int(a)-int(b))) for a,b in zip(text,text[1:])) or "0")

def check(r):
    y=10**r
    x=y*y
    n=(40*x-1)//3
    m=tri(n)
    word="8"*(2*r)+"9"+"1"*(2*r+1)
    assert str(m)==word
    d=difference(m)
    j=6*y
    assert d==18*x and tri(j)-d==3*y
    ds,ts=str(d),str(tri(j))
    assert len(ds)==len(ts)==2*r+2
    assert [p for p,(a,b) in enumerate(zip(reversed(ds),reversed(ts))) if a!=b]==[r]

def preimage_types():
    return [(a,b,c,d) for a in range(1,10) for b in range(10) if abs(a-b)==1
            for c in range(10) if abs(b-c)==8 for d in range(10) if abs(c-d)==3]

if __name__=="__main__":
    for r in range(1,301):check(r)
    print("First 300 parameter values agree with the all-width identities.")
    print("Digit run types:",preimage_types())
