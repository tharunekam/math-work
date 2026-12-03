"""Exploratory upper bounds for aligned height-three cover; no solver dependency."""
from bisect import bisect_left
from itertools import combinations
from functools import cache
from math import isqrt
import argparse

@cache
def universe(bits):
    words = [1 << j for j in range(bits)]
    return sorted({sum(x) for n in range(3) for x in combinations(words,n)})

def cover(L,W,spacing=73):
    size=L+W
    masks=universe(size.bit_length())
    weights=[bisect_left(masks,size-c)-bisect_left(masks,max(0,L-c)) for c in range(size)]
    # At most this many distinct aligned centers by the two-occurrence difference bound.
    K=(1+isqrt(1+16*(size-1)))//2
    used=[]
    def price(lam):
        D=[0]*(size+spacing)
        count=[0]*(size+spacing)
        for i,w in enumerate(weights,spacing):
            a=D[i-1]; b=D[i-spacing]+w-lam
            if b>a:
                D[i]=b; count[i]=1+count[i-spacing]
            else:
                D[i]=a; count[i]=count[i-1]
        return D[-1]+K*lam,count[-1]
    lo=0; hi=max(weights)
    while lo<hi:
        mid=(lo+hi)//2
        value,count=price(mid)
        used.append(value)
        if count>K: lo=mid+1
        else: hi=mid
    used.append(price(lo)[0])
    # Old-only amounts have one B plus an ordinary binary weight-at-most-two residual.
    bits=(W-1).bit_length()
    old=1+bits+bits*(bits-1)//2
    return min(used),old

def pick(L,spacing):
    W=9
    while True:
        w,o=cover(L,W,spacing)
        if w+o<W:
            return W,w,o
        W=max(W+1,int(W*1.12))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('L',type=int);parser.add_argument('J',type=int)
    parser.add_argument('--spacing',type=int,default=73)
    args=parser.parse_args()
    L=args.L
    for j in range(args.J):
        W,w,o=pick(L,args.spacing)
        print(j,L,W,w,o,(L+W+7)/(1<<j),flush=True)
        L=2*(L+W+7)
