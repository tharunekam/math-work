"""Finite-length signed-price pressure, all rounding upwards with exact integers.

Run one pass per desired tilt, then compare the integer exceptional-word upper
bounds. The rational parameter intervals are optimized separately at each
length. No floating-point result is trusted in any bound.
"""

import argparse
import json
import hashlib
import sys
from fractions import Fraction as F
from functools import cache
from pathlib import Path

import numpy as np


SCALEBITS=19
Q=1<<SCALEBITS


@cache
def power_upper(exp):
    p,d=exp.as_integer_ratio()
    k=int(2.0**float(exp)*Q)+2
    assert k**d >= 1<<(SCALEBITS*d+p)
    return k


@cache
def power_table(t,d):
    precision=1<<48
    root=int(2.0**(t/d)*precision)+2
    assert root**d >= (precision**d << t)
    val=precision;out=[]
    for i in range(d+1):
        out.append((val*Q+precision-1)//precision)
        val=(val*root+precision-1)//precision
    return out


def pass_moment(theta, radius, tilt, L):
    p,d=theta.as_integer_ratio()
    n=d-p
    pos=np.arange(d+1,dtype=np.int64)
    delta=pos-n
    g=np.minimum(p,delta+n)
    to0=g+n
    to1=np.maximum(delta-p,-n)+n
    table=np.array(power_table(tilt,d),dtype=np.int64)
    weights=table[g]
    # Direct end costs and reflected end costs, including initial price.
    # The extra reflected final output plus initial prefix is tilt*i/d.
    vec=np.stack([np.full(d+1,Q,dtype=np.int64),
                  table])
    # Actual matrix output before this power is vec * 2^(exponent).
    exponent=[-SCALEBITS,-SCALEBITS]
    out=[0]
    for l in range(1,L+1):
        # With <=32-bit mantissas after normalization, weights below 2^28
        # and two summands, every operation below stays within signed int64.
        assert int(vec.max())*(Q+int(weights.max()))+Q-1 < (1 << 63)
        vec=(vec[:,to0]*Q+vec[:,to1]*weights[None,:]+Q-1)//Q
        for i in (0,1):
            shift=max(0,int(vec[i].max()).bit_length()-31)
            if shift:
                vec[i]=(vec[i]+(1<<shift)-1)>>shift
                exponent[i]+=shift
        def number(m,e):
            if e>=0:return m<<e
            return (m+(1<<(-e))-1)>>(-e)
        value=number(int(vec[0,-1]),exponent[0])+number(int(vec[1,0]),exponent[1])
        # Supremum over the interval costs <= radius*(l+1). Split integer
        # part before using the checked rational upper factor.
        correction=tilt*radius*(l+1)
        whole=correction.numerator//correction.denominator
        value=((value*power_table(1,correction.denominator)[correction.numerator % correction.denominator]+Q-1)//Q)<<whole
        out.append(value)
    return out


def best_partition(lo,hi,depth,tilt,L):
    mid=(lo+hi)/2; radius=(hi-lo)/2
    own=pass_moment(mid,radius,tilt,L)
    if depth==0:return own
    left=best_partition(lo,mid,depth-1,tilt,L)
    right=best_partition(mid,hi,depth-1,tilt,L)
    return [min(a,b+c) for a,b,c in zip(own,left,right)]


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--tilt',type=int,default=12);ap.add_argument('--width',type=int,default=512);ap.add_argument('--depth',type=int,default=6);ap.add_argument('--certified-intervals',action='store_true')
    args=ap.parse_args();assert 2<=args.tilt<=16
    if args.certified_intervals:
        from check_dual_pressure import partition
        pieces=[];partition(F(0),F(1,2),pieces)
        vals=[0]*(args.width+1)
        for a,b in pieces:
            part=best_partition(a,b,args.depth,args.tilt,args.width)
            vals=[v+x for v,x in zip(vals,part)]
    else:
        vals=best_partition(F(0),F(1,2),args.depth,args.tilt,args.width)
    result=[{'l':l,'pressure_hex':hex(v)} for l,v in enumerate(vals) if l]
    mode='certified' if args.certified_intervals else 'dyadic'
    f=Path(__file__).with_name(f'finite-pressure-t{args.tilt}-{mode}-d{args.depth}-l{args.width}.json')
    f.write_text(json.dumps({'width':args.width,'depth':args.depth,'tilt':args.tilt,'certified_intervals':args.certified_intervals,'scalebits':SCALEBITS,'argv':sys.argv,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'rows':result},separators=(',',':'))+'\n')
    print('Exact directed finite pressure, tilt',args.tilt,'all widths through',args.width,'depth',args.depth)


if __name__=='__main__':main()
