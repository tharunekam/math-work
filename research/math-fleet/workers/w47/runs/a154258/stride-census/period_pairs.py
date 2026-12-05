"""Classify all surviving exact short-state periods using the completed five-point searches."""
from functools import lru_cache
from math import gcd,lcm,isqrt
from pathlib import Path
import json,sys


def prime_list(bound):
    return [p for p in range(2,bound+1) if all(p%q for q in range(2,isqrt(p)+1))]
def cycle(q):
    x,y=0,1; length=0
    while not length or (x,y)!=(0,1):x,y=y,(x+y)%q;length+=1
    return length
def divisors(n):
    out=[1];p=2
    while p*p<=n:
        z=1;mult=[]
        while n%p==0:n//=p;z*=p;mult.append(z)
        out += [d*z for d in out for z in mult]
        p=3 if p==2 else p+2
    if n>1:out += [d*n for d in out]
    return sorted(out)
def doubling(n):
    if n==0:return 0,1
    a,b=doubling(n//2);x=a*(2*b-a);y=a*a+b*b
    return (y,x+y) if n%2 else (x,y)
@lru_cache(None)
def actual_minima(Ts,threshold):
    small=prime_list(threshold);mins=[]
    for t in Ts:
        if t%2 or any(t%d==0 for d in mins):continue
        if t>50000:raise ValueError(('large primitive period needs a distinct argument',t))
        a,b=doubling(t);g=gcd(a,b-1)
        for p in small:
            while g%p==0:g//=p
        if g>1:mins.append(t)
    return tuple(mins)

def classify(bound,parity,folders):
    periods=[cycle(q) for q in prime_list(bound) if q!=2]
    ds=set()
    for source in folders:
        location=Path(source)
        if location.is_dir():
            packets=(json.loads(path.read_text()) for path in location.glob('*_*.json'))
        else:
            packets=(row for group in json.loads(location.read_text()) for row in group['rows'])
        for packet in packets:
            if packet['base']<bound:continue
            D=packet['stride'];out=packet['parity_searches'][parity]
            if 'cover=0' in out:ds.add(D)
    if not ds:raise ValueError('no finished stride searches')
    ds=sorted(ds);L=lcm(6,*periods,*ds);divs=tuple(divisors(12*L));full=(1<<len(ds))-1
    def mask(t):
        if t==0:return 0
        return sum(1<<i for i,d in enumerate(ds) if t//gcd(t,d)<=4)
    large=actual_minima(divs,2200);other=actual_minima(divs,156)
    possible=[(u,v) for u in (0,*large) for v in (0,*other) if mask(u)|mask(v)==full]
    return {'base':bound,'parity':parity,'L':L,'closed_strides':ds,'divisors_of_12L':len(divs),
            'minimal_periods_large':large,'minimal_periods_second':other,
            'pair_count':len(possible),'viable_minimal_divisor_pairs':possible}
if __name__=='__main__':
    print(json.dumps([classify(int(sys.argv[1]),p,sys.argv[2:]) for p in (0,1)],indent=2))
