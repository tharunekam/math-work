"""Bound stationary coverage for any cubic multiplier on the two nonzero mod-3 bands."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd,isqrt,prod
from pathlib import Path


def small_primes(n):
    sieve=bytearray(n+1)
    for p in range(2,isqrt(n)+1):
        if not sieve[p]:
            sieve[p*p::p]=b"\x01"*((n-p*p)//p+1)
    return (p for p in range(2,n+1) if not sieve[p])


def primitive_order(base,p):
    d=p-1
    v=d
    for q in range(2,isqrt(v)+1):
        if v%q:
            continue
        while v%q==0:
            v//=q
        while d%q==0 and pow(base,d//q,p)==1:
            d//=q
    if v>1:
        while d%v==0 and pow(base,d//v,p)==1:
            d//=v
    assert pow(base,d,p)==1
    return d


def main():
    data=json.loads(Path(__file__).with_name("stripe-720-cube-stationary.json").read_text())
    n=3**720-1
    bound=data["trial_bound"]
    small=[]
    for p in small_primes(bound):
        e=0
        while n%p==0:
            n//=p
            e+=1
        if e:
            small.append([p,e])
    assert small==data["factors"] and str(n)==data["remaining"]
    assert prod(p**e for p,e in small)*n==3**720-1
    t=data["max_distinct_unfactored"]
    assert (bound+1)**t<=n<(bound+1)**(t+1)
    a=1
    for _ in range(1,data["order_exclusion"]+1):
        a=8*a%n
        assert gcd(n,a-1)==1
    admissible=[[p,primitive_order(8,p)] for p,_ in small if p>3 and
                (p%3!=1 or pow(2,(p-1)//3,p)==1)]
    assert admissible==data["small_admissible"]
    hs=[h for p,h in admissible[:5]]
    assert hs==[4,10,8,5,20]
    masks=[[sum(1<<x for x in range(40) if x%h==r) for r in range(h)] for h in hs]
    hist=Counter()
    for a,b,c,d in product(range(10),range(8),range(5),range(20)):
        m=masks[0][0]|masks[1][a]|masks[2][b]|masks[3][c]|masks[4][d]
        hist[m.bit_count()]+=1
    assert dict(hist)=={int(k):v for k,v in data["small_histogram"].items()}
    assert max(hist)==26 and sum(hist.values())==8000
    upper=Fraction(26,40)+sum(Fraction(1,h) for _,h in admissible[5:])+Fraction(t,data["order_exclusion"]+1)
    assert str(upper)==data["stationary_upper"] and upper<Fraction(2,3)
    print("Stationary divisor upper bound in each nonzero cubic band:",upper)
    return upper


if __name__=="__main__":
    main()
