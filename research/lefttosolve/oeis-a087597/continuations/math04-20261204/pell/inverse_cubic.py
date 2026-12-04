"""Invert every cubic input for fixed terminal and leading quadratic output indices."""
import argparse
import json
from functools import lru_cache
from math import isqrt
from inverse_output import jumps


def read_signed(e,digit):
    """The unique signed jump word, carrying the current input digit."""
    b=0
    scale=1
    while e:
        new=(digit+e)%10
        delta=new-digit
        e=(e-delta)//10
        b+=scale*abs(delta)
        digit=new
        scale*=10
    return b,digit


@lru_cache(None)
def low_rows(s0):
    B=5*s0*(s0+1)
    rows=[]
    for a0 in range(10):
        for low,e in jumps(B,a0):
            K=9-8*a0-8*e
            if K>0:
                r0=isqrt(K)
                if r0*r0==K:rows.append((r0,low,a0))
    return rows


@lru_cache(None)
def high_rows(s2):
    B=5*s2*s2
    rows=[]
    for lower in range(10):
        for h,e in jumps(B,lower):
            if h not in (2,5,8):continue
            raw={2:4,5:2,8:8}[h]
            while raw<=abs(e):
                if raw%4==0 and e%raw==0:
                    for r3 in (raw,-raw):
                        r1=-4*e//r3
                        rows.append((r3,r1,lower,h))
                raw*=10
    return rows


def cubic(s0,s2):
    hits=[]
    for r0,lower,a0 in low_rows(s0):
        for r3,r1,upper,h in high_rows(s2):
            b1,first=read_signed(-r0*r1//4,lower)
            s1,rem=divmod(b1,5*(2*s0+1))
            if rem or not s1:continue
            b2,second=read_signed(-r1*r1//8,first)
            if b2!=5*(s1*s1+(2*s0+1)*s2):continue
            b3,third=read_signed(-r0*r3//4,second)
            if b3!=10*s1*s2 or third!=upper:continue
            sg=1 if r3>0 else -1
            p=((sg*r0-3)//2,sg*r1//2,0,sg*r3//2)
            assert sum(p)%3==0
            hits.append(dict(S=(s0,s1,s2),P=p,low=a0,high=h))
    return hits


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--constant-max',type=int,default=100)
    p.add_argument('--leading-max',type=int,default=1000)
    p.add_argument('--extra-decimal-shifts',type=int,default=0)
    a=p.parse_args()
    start=list(range(a.constant_max+1))
    end=list(range(1,a.leading_max+1))
    for j in range(1,a.extra_decimal_shifts+1):
        start.extend(v*10**j for v in range(1,10))
        end.extend(v*10**j for v in range(1,100))
    start=sorted(set(start));end=sorted(set(end))
    low=[c for c in start if low_rows(c)]
    high=[c for c in end if high_rows(c)]
    hits=[]
    for s2 in high:
        for s0 in low:
            hits.extend(cubic(s0,s2))
    print(json.dumps(dict(scope=vars(a),terminal_values=len(start),leading_values=len(end),
          endpoint_pairs=len(start)*len(end),feasible_terminal=low,
          feasible_leading_count=len(high),hits=hits),indent=2))


if __name__=='__main__':
    main()
