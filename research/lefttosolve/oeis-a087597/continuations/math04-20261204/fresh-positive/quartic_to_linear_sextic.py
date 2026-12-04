"""Recover every nonconstant linear lower extension at the assigned upper and terminal states."""
import argparse
import hashlib
import json
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
from quartic_to_sextic import PELL,read_signed,square_at,upper_profiles,words

HERE=Path(__file__).resolve().parent
TERMINAL_FILE=HERE/'cubic-terminal-100m.json'


def only_power_ten(x):
    if x<=0:return False
    while x%10==0:x//=10
    return x==1


@lru_cache(maxsize=4096)
def signed_to(word,upper):
    return sorted({e for low in range(10) for end,e in words(word,low) if end==upper})


def terminals():
    decoded=[]
    for s0,r0,start,units in json.loads(TERMINAL_FILE.read_text())['terminal_rows']:
        V=2*s0+1
        coprime=V
        while coprime%5==0:coprime//=5
        decoded.extend((A,V,start,units,coprime) for A in (r0,-r0))
    return decoded


def exact(R,Y,terminal,top):
    A,V,start,units,_=terminal
    assert R[0]==A and Y[0]==V
    assert read_signed((9-A*A)//8-units,units)==(5*(V*V-1)//4,start)
    d=start
    for i in range(1,11):
        b,d=read_signed(-square_at(R,i)//8,d)
        if 4*b!=5*square_at(Y,i):return None
    if d!=top or sum(R)%3:return None
    sign=1 if R[-1]>0 else -1
    return dict(P=[(sign*x-(3 if i==0 else 0))//2 for i,x in enumerate(R)],
                S=[(x-(1 if i==0 else 0))//2 for i,x in enumerate(Y)],units=units,top=top)


def extend(r,s,old_d2,top,rows,counts):
    r0,r1,r2,r4=r
    s0,s1,s2,s3=s
    y0=2*s0+1
    e3=-r1*r2//4
    B3,old_d3=read_signed(e3,old_d2)
    assert B3==5*(y0*s3+2*s1*s2)
    e1=-r0*r1//4
    B1=5*y0*s1
    for signed in signed_to(B3,old_d3):
        num=4*(e3-signed)
        if not num:continue
        k0=100
        while (k0*num)%(20*abs(r4)):k0*=10
        u0=k0*num//r4
        counts['nonzero_high_ratios']+=1
        e5base=k0*k0*e1-k0*u0*r2//4
        diffs={read_signed(e5base,d4)[0]-k0*k0*B1 for d4 in range(10)}
        diffs=[v for v in diffs if v>0]
        if not diffs:continue
        for terminal in rows:
            A,V,d0,_,coprime=terminal
            f1=read_signed(-A*u0//4,d0)[0]
            if f1%coprime:continue
            counts['terminal_integrality_choices']+=1
            right=5*k0*V*V*s3
            sub=2*k0*s2*f1
            for diff in diffs:
                denominator=V*diff-sub
                if denominator<=0 or right%denominator:continue
                t=right//denominator
                if not only_power_ten(t):continue
                v1,rem=divmod(2*t*f1,5*V)
                if rem or v1%2:continue
                counts['exact_decimal_scales']+=1
                k=t*k0
                R=[A,t*u0,k*r0,k*r1,k*r2,0,k*r4]
                Y=[V,v1,k*y0,2*k*s1,2*k*s2,2*k*s3]
                hit=exact(R,Y,terminal,top)
                if hit is not None:yield hit


def run(first,last):
    counts=Counter();hits=[]
    rows=terminals()
    for r,s,d2,top in upper_profiles(first,last):
        counts['upper_profiles']+=1
        hits.extend(extend(r,s,d2,top,rows,counts))
    files=[Path(__file__),HERE/'quartic_to_sextic.py',HERE/'quartic_linear_reconstruct.py',
           TERMINAL_FILE,PELL/'inverse_cubic.py',PELL/'inverse_cubic_shifts.py',PELL/'inverse_output.py']
    return dict(old_abs_r1_interval=[first,last],terminal_rows=len(rows)//2,both_terminal_root_signs=True,
                shape='Rnew=A0+A1X+10^b X²R, Ynew=V0+V1X+10^b X²Y',
                nonzero_A1=True,exponent_b_unrestricted=True,
                counts=dict(counts),hits=hits,full_target_checked=False,
                source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('first',type=int)
    p.add_argument('last',type=int)
    a=p.parse_args();assert 1<=a.first<=a.last
    print(json.dumps(run(a.first,a.last),indent=2))
