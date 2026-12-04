"""Enumerate a subset of Pell parameters and exact certified seed witnesses."""
from math import isqrt
import sys

def parameters(steps):
    # 2q²-3p²=5. Unit 5+2sqrt(6) sends (p,q) to (5p+4q,6p+5q).
    # Use several small, exactly checked seed representatives.
    found=set()
    for p0 in range(1,70):
        q0=isqrt((3*p0*p0+5)//2)
        if 2*q0*q0-3*p0*p0!=5:
            continue
        p,q=p0,q0
        for _ in range(steps):
            if p>1 and (p*p-1)%6==0:
                found.add(p)
            p,q=5*p+4*q,6*p+5*q
    return sorted(found)

if __name__=='__main__':
    radius,steps=map(int,sys.argv[1:3])
    for i,p in enumerate(parameters(steps)):
        a=(p*p-1)//6;b=3*a+1;c=24*a*a+12*a+1
        print('dujella4',p,a,b,c,radius,3,2,3,8,3,0,2,3)
