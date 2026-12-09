"""Graft a two-degree lower end onto exact partial quartic upper matches."""
import argparse
import hashlib
import json
from collections import Counter
from math import gcd,isqrt
from pathlib import Path
from quartic_linear_reconstruct import PELL,can_move,divisors,read_signed,words

HERE=Path(__file__).resolve().parent


def upper_profiles(first,last):
    for mag in range(20*((first+19)//20), last+1, 20):
        for r1 in (mag,-mag):
            max_s1=isqrt(3610*r1*r1)//20
            for h,lead in ((2,4),(5,2),(8,8)):
                for j in range(4):
                    base_r4=lead*10**j
                    if base_r4%4:continue
                    for r4 in (base_r4,-base_r4):
                        for d4 in range(10):
                            B5,d5=read_signed(-r1*r4//4,d4)
                            if B5%10:continue
                            for s3 in divisors(B5//10):
                                s2=B5//(10*s3)
                                if s3%2 or (s2-r4//4)%2:continue
                                B6=5*s3*s3
                                if not can_move(B6,d5,h):continue
                                for top,e6 in words(B6,d5):
                                    if top!=h:continue
                                    r2,rem=divmod(-4*e6,r4)
                                    if rem or r2%20 or (r1//4+s2-r2//4)%2:continue
                                    for d2 in range(10):
                                        B3,d3=read_signed(-r1*r2//4,d2)
                                        val,rem=divmod(B3-5*s3,10)
                                        common=gcd(s2,s3)
                                        if rem or val<=0 or val%common:continue
                                        mod=s3//common
                                        base=val//common*pow(s2//common,-1,mod)%mod if mod>1 else 0
                                        for s1 in range(base or mod,min(max_s1,val//s2)+1,mod):
                                            if (s1-r1//4)%2:continue
                                            s0=(val-s1*s2)//s3
                                            y0=2*s0+1
                                            B4=5*(s2*s2+2*s1*s3)
                                            u=isqrt(10*y0*y0-1)
                                            if not r2*r2-2*u*abs(r4)<=8*B4<=19*(r2*r2+2*u*abs(r4)):continue
                                            if not can_move(B4,d3,d4):continue
                                            for end,e4 in words(B4,d3):
                                                if end!=d4:continue
                                                r0,rem=divmod(-8*e4-r2*r2,2*r4)
                                                if rem or not 0<r0<=u or r0%2==0:continue
                                                yield (r0,r1,r2,r4),(s0,s1,s2,s3),d2,h


def square_at(coefs,i):
    return sum(coefs[j]*coefs[i-j] for j in range(max(0,i-len(coefs)+1),min(i,len(coefs)-1)+1))


def v2(n):
    return (n&-n).bit_length()-1


def extend(r,s,old_d2,top,counts):
    r0,r1,r2,r4=r
    s0,s1,s2,s3=s
    y0=2*s0+1
    e1=-r0*r1//4
    e2=-(r1*r1+2*r0*r2)//8
    B1=5*y0*s1
    B2=5*(s1*s1+y0*s2)
    for d4 in range(10):
        unsigned,d5=read_signed(e1,d4)
        diff=unsigned-B1
        if diff<=0:continue
        b=v2(s3)-v2(diff)
        if b<2:continue
        k=10**b
        V,rem=divmod(k*diff,5*s3)
        if rem:continue
        assert V%2
        counts['positive_odd_V']+=1
        if not can_move(B2,d5,old_d2):continue
        for d6,signed in words(B2,d5):
            if d6!=old_d2:continue
            A,rem=divmod(4*k*(e2-signed),r4)
            if rem or not A%2:continue
            counts['odd_A']+=1
            R=[A,0,k*r0,k*r1,k*r2,0,k*r4]
            Y=[V,0,k*y0,2*k*s1,2*k*s2,2*k*s3]
            c=(9-A*A)//8
            a0=c%10
            B,d=read_signed(c-a0,a0)
            if B!=5*(V*V-1)//4:continue
            counts['terminal_equalities']+=1
            for i in range(1,11):
                B,d=read_signed(-square_at(R,i)//8,d)
                if 4*B!=5*square_at(Y,i):break
            else:
                if d!=top or sum(R)%3:continue
                sign=1 if R[-1]>0 else -1
                P=[(sign*x-(3 if i==0 else 0))//2 for i,x in enumerate(R)]
                S=[(x-(1 if i==0 else 0))//2 for i,x in enumerate(Y)]
                yield dict(P=P,S=S,units=a0,top=top)


def run(first,last):
    counts=Counter();hits=[]
    for r,s,old_d2,top in upper_profiles(first,last):
        counts['old_positive_odd_upper_profiles']+=1
        hits.extend(extend(r,s,old_d2,top,counts))
    files=[Path(__file__),HERE/'quartic_linear_reconstruct.py',PELL/'inverse_cubic.py',
           PELL/'inverse_cubic_shifts.py',PELL/'inverse_output.py']
    return dict(old_quartic_abs_r1_interval=[first,last],old_profiles='positive odd terminal candidates of quartic linear constructor, prior to actual terminal equality',
                new_shape='Rnew=A+10^b X^2 Rold, Ynew=V+10^b X^2 Yold; b unrestricted, A signed odd, V positive odd',
                counts=dict(counts),hits=hits,full_target_checked=False,
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('first',type=int)
    p.add_argument('last',type=int)
    a=p.parse_args()
    assert 1<=a.first<=a.last
    print(json.dumps(run(a.first,a.last),indent=2))
