"""Independent Python replay of the Fermat overcount of all possible terminal primes."""
from bisect import bisect_right
from math import gcd, isqrt
import json
import sys


def prime(n):
    return n > 1 and all(n % p for p in range(2, isqrt(n)+1))


def recompute(b,limit,retained=None):
    top=1<<b
    powers=[1]
    while powers[-1]*53<=top:
        powers.append(53*powers[-1])
    tables=[]
    for r in range(3,limit+1,2):
        if r==53 or not prime(r):
            continue
        first={1:0}
        a=2 % r
        while a not in first:
            first[a]=len(first); a=a*2%r
        tables.append((r,first))
    masks=range(1,b+1)
    totals=[]
    exponents={x for x in masks if prime(x)}
    for w,v in enumerate(powers):
        cap=(top//v).bit_length()-1
        forbidden=set()
        for r,first in tables:
            # 2^u * 53^w = 1 modulo r; remove all such u except when the candidate equals r.
            a=first.get(pow(v,-1,r))
            if a is None:continue
            for u in range(a or len(first),cap+1,len(first)):
                if u > r.bit_length() or (v<<u)-1 != r:forbidden.add(u)
        count=weight=checked=0
        for u in range(1,cap+1):
            if u in forbidden:continue
            if (w and gcd(w,u)>1) or (not w and u not in exponents):continue
            n=(v<<u)-1
            if n<3 or n==53:continue
            checked+=1
            if pow(2,n-1,n)!=1:continue
            if retained is not None:retained.append((u,w))
            count+=1;weight+=len(powers)-bisect_right(powers,n+1)+w
        totals.append((checked,count,weight))
    tests,ct,weight=map(sum,zip(*totals))
    return {'bits':b,'trial':limit,'max_log53':len(powers)-1,'fermat_tests':tests,
        'terminal_candidates':ct,'ordinary_capacity':weight,'full_capacity':weight+len(powers)}


if __name__=='__main__':
    spec=json.load(open(sys.argv[1]))
    replay=recompute(spec['bits'],spec['trial'])
    if replay!=spec: raise ValueError((replay,spec))
    print(json.dumps(replay))
