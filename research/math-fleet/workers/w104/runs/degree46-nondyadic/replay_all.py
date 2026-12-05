"""Independently verify every finite field, fibre and small positive case."""
import csv
from pathlib import Path
from select_moduli import irred,rem
base=Path(__file__).parent

def bmul(x,y,mod):
    z=0
    while y:
        if y&1:z^=x
        y>>=1
        x<<=1
    return rem(z,mod)

def fpow(x,n,mod):
    z=1
    while n:
        if n&1:z=bmul(z,x,mod)
        x=bmul(x,x,mod)
        n>>=1
    return z

def check(m,low,b,xs):
    n=2*m;mod=(1<<n)|low
    assert irred(n,low)
    assert len(xs)==len(set(xs))==6 and all(0<=x<1<<n for x in xs)
    assert all(fpow(x,(1<<m)+11,mod)^fpow(x^1,(1<<m)+11,mod)==b for x in xs)
    return m

covered=set()
with (base/'small.csv').open() as s:
    for ms,ls,ds,bs,*row in csv.reader(s):
        m,low,delta=int(ms),int(ls),int(ds)
        if m>3:
            covered.add(check(m,low,int(bs,16),[int(h,16) for h in row]))
            continue
        assert irred(2*m,low)
        mod=(1<<(2*m))|low
        ds=[fpow(x,(1<<m)+11,mod)^fpow(x^1,(1<<m)+11,mod) for x in range(1<<(2*m))]
        assert max(ds.count(b) for b in set(ds))==delta==4
with (base/'finite.csv').open() as s:
    for ms,ls,state,bs,*row in csv.reader(s):
        if state=='six':
            covered.add(check(int(ms),int(ls),int(bs,16),[int(h,16) for h in row[:-1]]))
assert covered==set(range(5,58,2))
print("Independently replayed six derivative inputs in all 27 odd half-degrees from 5 to 57, and exact uniformity 4 at half-degrees 1 and 3.")
