"""Test coefficientwise Mahler digit lifts of the three exact class-7 branches."""
import argparse
from math import isqrt
import numpy as np


def tower(base, start, K):
    x=0
    while x<=K:
        yield x
        x=base*x+start


def coefficients(K):
    ts=np.array([j*(j+1)//2 for j in range(isqrt(2*K)+1)],dtype=np.int64)
    ts=ts[ts<=K]
    g=np.zeros(K+1,dtype=np.int64)
    h=np.zeros_like(g)
    for t in ts:
        g[t+ts[:np.searchsorted(ts,K-t,side="right")]]+=1
        if 4*t<=K:
            h[4*t+ts[:np.searchsorted(ts,K-4*t,side="right")]]+=1
    c=np.zeros_like(g)
    for a in tower(9,1,K):
        for b in tower(25,3,K):
            for s,ker,factor in ((a+b,h,2),(4*a+b,g,1),(a+4*b,g,1)):
                if s<=K:
                    c[s:]+=factor*ker[:K+1-s]
    return c


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("K",type=int)
    args=parser.parse_args()
    c=coefficients(args.K)
    print(f"exact 7-branch coefficients computed for 0 <= k <= {args.K}")
    for radix in (9,25):
        failing=[]
        for digit in range(radix):
            target=c[digit::radix]
            bad=np.flatnonzero(target<c[:len(target)])
            if len(bad):
                i=int(bad[0])
                failing.append((digit,i,int(c[i]),int(target[i])))
        print(f"radix={radix} failures={len(failing)} "
              f"(digit,k,C(k),C(radix*k+digit))={failing}")
