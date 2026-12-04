"""Recover all quartic identities at any finite list of primitive R1 coefficients."""
import argparse
import hashlib
import json
import sys
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
PELL=HERE.parent/'pell'
sys.path.insert(0,str(PELL))
from inverse_cubic import read_signed
from inverse_cubic_shifts import divisors,can_move
from inverse_output import jumps

words=lru_cache(16384)(jumps.__wrapped__)


def trial(r1,r4,top,counts):
    hits=[]
    size_limit=isqrt(3610*r1*r1)//20
    for d4 in range(10):
        B5,d5=read_signed(-r1*r4//4,d4)
        product,rem=divmod(B5,10)
        if rem:continue
        for s3 in divisors(product):
            s2=product//s3
            if s3%2 or (s2-r4//4)%2:continue
            B6=5*s3*s3
            if not can_move(B6,d5,top):continue
            for upper,e6 in words(B6,d5):
                if upper!=top:continue
                r2,rem=divmod(-4*e6,r4)
                if rem or r2%20 or (r1//4+s2-r2//4)%2:continue
                counts['high_signed_choices']+=1
                counts['maximum_s3_high_choice']=max(counts['maximum_s3_high_choice'],s3)
                for d2 in range(10):
                    B3,d3=read_signed(-r1*r2//4,d2)
                    value,rem=divmod(B3-5*s3,10)
                    if rem or value<=0:continue
                    common=gcd(s2,s3)
                    if value%common:continue
                    mod=s3//common
                    base=(value//common*pow(s2//common,-1,mod))%mod if mod>1 else 0
                    for s1 in range(base or mod,min(size_limit,value//s2)+1,mod):
                        if (s1-r1//4)%2:continue
                        s0=(value-s1*s2)//s3
                        y0=2*s0+1
                        B4=5*(s2*s2+2*s1*s3)
                        u=isqrt(10*y0*y0-1)
                        if not r2*r2-2*u*abs(r4)<=8*B4<=19*(r2*r2+2*u*abs(r4)):continue
                        if not can_move(B4,d3,d4):continue
                        counts['central_choices']+=1
                        for end,e4 in words(B4,d3):
                            if end!=d4:continue
                            r0,rem=divmod(-8*e4-r2*r2,2*r4)
                            if rem or not 0<r0<=u or r0%2==0:continue
                            counts['positive_odd_terminal_choices']+=1
                            c=(9-r0*r0)//8
                            a0=c%10
                            B0,d0=read_signed(c-a0,a0)
                            if B0!=5*s0*(s0+1):continue
                            counts['terminal_equalities']+=1
                            B1,d1=read_signed(-r0*r1//4,d0)
                            if B1!=5*y0*s1:continue
                            if read_signed(-(r1*r1+2*r0*r2)//8,d1)!=(5*(s1*s1+y0*s2),d2):continue
                            if (r0+r1+r2+r4)%3:continue
                            sign=1 if r4>0 else -1
                            P=[(sign*r0-3)//2,sign*r1//2,sign*r2//2,0,sign*r4//2]
                            hits.append(dict(P=P,S=[s0,s1,s2,s3],units=a0,top=top))
    return hits


def run(first,last):
    counts=Counter()
    hits=[]
    for mag in range(20*((first+19)//20),last+1,20):
        for r1 in (mag,-mag):
            for top,lead in ((2,4),(5,2),(8,8)):
                for j in range(4):
                    raw=lead*10**j
                    if raw%4:continue
                    for r4 in (raw,-raw):
                        hits+=trial(r1,r4,top,counts)
    files=[Path(__file__),HERE/'quartic-linear-construction.md',PELL/'inverse_cubic.py',
           PELL/'inverse_cubic_shifts.py',PELL/'inverse_output.py']
    return dict(shape='genuine strict P/3 plateau quartic input, cubic output',
                positive_magnitude_r1_inclusive=[first,last],r1_signs=[-1,1],
                normalized_decimal_shifts_inclusive=[0,3],all_other_coefficients_unrestricted=True,
                counts=dict(counts),hits=hits,full_target_checked=False,
                source_sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('first',type=int)
    p.add_argument('last',type=int)
    a=p.parse_args()
    assert 1<=a.first<=a.last
    print(json.dumps(run(a.first,a.last),indent=2))
