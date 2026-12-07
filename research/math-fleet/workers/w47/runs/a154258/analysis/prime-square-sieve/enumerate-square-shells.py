#!/usr/bin/env python3
"""Two independent enumerations of squared-prime shell exceptions."""
import argparse
import bisect
import json
import math

def count(limit):
    f = [0,1]
    while f[-1] <= 2*math.isqrt(limit):
        f.append(f[-1] + f[-2])
    h = sorted({a+b*b for a in f[2:] for b in f[2:]
                if (a%2 or b%2) and a+b*b<=2*math.isqrt(limit)})
    prime = bytearray([1])*(math.isqrt(limit)+1)
    prime[:2] = bytes(2)
    for p in range(2,math.isqrt(len(prime)-1)+1):
        if prime[p]:
            for q in range(p*p,len(prime),p):
                prime[q]=0
    inside = set(h)
    direct = []
    for n in range(limit+1):
        p=math.isqrt(n)
        if p>2 and prime[p] and n-p*p in inside:
            direct.append(n)
    heads=[]
    shells=[]
    for p in range(3,len(prime),2):
        if prime[p]:
            t=min(2*p,limit-p*p)
            i=bisect.bisect_right(h,t)
            heads.append([p,t,i])
            shells.extend(p*p+x for x in h[:i])
    assert direct==shells
    return {'limit':limit,'through450':bisect.bisect_right(direct,450),
            'above450':len(direct)-bisect.bisect_right(direct,450),
            'total':len(direct),'firstAbove450':next((n for n in direct if n>450),None),
            'primeShells':heads}
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('limit',type=int,nargs='?',default=2_000_000)
    print(json.dumps(count(parser.parse_args().limit),indent=2))
