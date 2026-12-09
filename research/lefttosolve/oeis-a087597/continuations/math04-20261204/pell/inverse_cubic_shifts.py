"""Exhaust every cubic coefficient at chosen normalized leading decimal shifts and terminal indices."""
import argparse
import json
from collections import Counter
from functools import lru_cache
from inverse_cubic import low_rows,read_signed


def val(n,p):
    c=0
    while n%p==0:
        n//=p
        c+=1
    return c


def val10(n):
    return len(str(n))-len(str(n).rstrip('0'))


@lru_cache(maxsize=2048)
def divisors(n):
    factors=[]
    for p in (2,5):
        e=val(n,p)
        if e:factors.append((p,e));n//=p**e
    p=3
    while p*p<=n:
        if n%p==0:
            e=val(n,p);factors.append((p,e));n//=p**e
        p+=2
    if n>1:factors.append((n,1))
    out=[1]
    for p,e in factors:out=[d*p**j for d in out for j in range(e+1)]
    return out


def can_move(b,low,high):
    bits=1<<low
    while b and bits:
        b,delta=divmod(b,10)
        bits=((bits<<delta)|(bits>>delta))&1023
    return bits&(1<<high)


def words(b,low):
    if not b:
        yield 0,low
        return
    b,delta=divmod(b,10)
    if not delta:
        for e,h in words(b,low):yield 10*e,h
    else:
        for d in (-delta,delta):
            if 0<=low+d<=9:
                for e,h in words(b,low+d):yield 10*e+d,h


def run(constants,rmax):
    stats=Counter()
    hits=[]
    for s0 in constants:
        for r0,low,a0 in low_rows(s0):
            for h,leading in ((2,4),(5,2),(8,8)):
                lo=min(val(leading,2)-val(r0,2),val(leading,5)-val(r0,5))
                hi=max(val(leading,2)-val(r0,2),val(leading,5)-val(r0,5))
                for j in range(rmax+1):
                    raw=leading*10**j
                    if raw%4:continue
                    for r3 in (raw,-raw):
                        for digit2 in range(10):
                            B3,digit3=read_signed(-r0*r3//4,digit2)
                            if B3%10:continue
                            product=B3//10
                            stats['terminal_high_seam_states']+=1
                            for s2 in divisors(product):
                                s1=product//s2
                                B1=5*(2*s0+1)*s1
                                B4=5*s2*s2
                                stats['factor_pairs']+=1
                                gap=val10(B4)-val10(B1)-j
                                if not lo<=gap<=hi:continue
                                stats['valuation_filter']+=1
                                if not can_move(B4,digit3,h):continue
                                B2=5*(s1*s1+(2*s0+1)*s2)
                                if not any(can_move(B1,low,d) and can_move(B2,d,digit2)
                                           for d in range(10)):continue
                                stats['digit_path_filter']+=1
                                for E1,digit1 in words(B1,low):
                                    r1,rem=divmod(-4*E1,r0)
                                    if rem or r1%4:continue
                                    if read_signed(-r1*r1//8,digit1)!=(B2,digit2):continue
                                    if read_signed(-r1*r3//4,digit3)!=(B4,h):continue
                                    sg=1 if r3>0 else -1
                                    P=((sg*r0-3)//2,sg*r1//2,0,sg*r3//2)
                                    assert sum(P)%3==0
                                    hits.append(dict(S=(s0,s1,s2),P=P,a0=a0,h=h))
    return stats,hits


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--constant',type=int,default=2000)
    p.add_argument('--max-shift',type=int,required=True)
    a=p.parse_args()
    stats,hits=run(range(a.constant+1),a.max_shift)
    print(json.dumps(dict(scope=vars(a),all_other_coefficients_unrestricted=True,
                          counts=stats,hits=hits),indent=2))
