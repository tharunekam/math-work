#!/usr/bin/env python3
"""Explore the k=5 coupled Jacobi conditions at all rows, columns and individual cells."""
import hashlib
import json
import math
import random
from collections import Counter
from pathlib import Path

def smooth_code(t):
    # Characters of -1, 2, 3 at a packet form the three coordinate bits.
    code=int(t<0)
    t=abs(t)
    assert t
    for p,bit in [(2,2),(3,4)]:
        while t%p==0:
            t//=p
            code^=bit
    assert t==1,t
    return code

def character(U):
    assert math.gcd(U,6)==1
    return ((U%4==3) | ((U%8 in (3,5))<<1) | ((U%12 in (5,7))<<2))

def split(t):
    u=t
    e2=e3=0
    while u%2==0: u//=2; e2+=1
    while u%3==0: u//=3; e3+=1
    return t//u,u,e2,e3

def block(n):
    v=[split(n+i) for i in range(1,6)]
    s,A,e2,e3=zip(*v)
    return dict(start=n,s=s,A=A,ve=(sum(e2),sum(e3)),
                maxe=(max(e2),max(e3)),chi=[character(t) for t in A])

def system(a,b,lo,hi):
    c=[24,-6,4,-6,24]
    rows=[]
    def emit(mask,rhs):
        rows.append((mask<<1)|rhs)
    def at(i,j,code):
        return code<<(3*(5*i+j))
    for i in range(5):
        for bit in range(3):
            emit(sum(at(i,j,1<<bit) for j in range(5)),(lo['chi'][i]>>bit)&1)
    for j in range(5):
        for bit in range(3):
            emit(sum(at(i,j,1<<bit) for i in range(5)),(hi['chi'][j]>>bit)&1)
    for i in range(5):
        for j in range(5):
            mask=at(i,j,smooth_code(a*b*c[i]*c[j]*lo['s'][i]*hi['s'][j])^1)
            for l in range(5):
                if l!=j:
                    mask^=at(i,l,smooth_code((j-l)*hi['s'][j]))
            for r in range(5):
                if r!=i:
                    mask^=at(r,j,smooth_code((i-r)*lo['s'][i]))
            emit(mask,(lo['chi'][i]&hi['chi'][j])&1)
    return rows

def solve(rows):
    pivots={}
    for row in rows:
        while row>1 and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row==1:
            return False,len(pivots)
        if row:
            pivots[row.bit_length()]=row
    return True,len(pivots)

def ratios(lo,hi):
    if lo['maxe']!=hi['maxe']:
        return None
    s,t=math.prod(lo['s']),math.prod(hi['s'])
    if t<=s: return None
    g=math.gcd(s,t)
    a,b=s//g,t//g
    if 12%(a*b): return None
    ca=cb=0
    for z in lo['chi']: ca^=z
    for z in hi['chi']: cb^=z
    if ca!=cb: return None
    return a,b

def actual_packets(n,m):
    lo,hi=block(n),block(m)
    if math.lcm(*range(n+1,n+6))!=math.lcm(*range(m+1,m+6)):return False
    AA,BB=math.prod(lo['s']),math.prod(hi['s'])
    g=math.gcd(AA,BB)
    rows=system(AA//g,BB//g,lo,hi)
    vector=0
    for i,A in enumerate(lo['A']):
        for j,B in enumerate(hi['A']):
            vector |= character(math.gcd(A,B))<<(3*(5*i+j))
    assert all(((row>>1)&vector).bit_count()%2==row%2 for row in rows)
    return True

def main():
    # The actual congruence is checked on every overlapping or equal positive control.
    controls=0
    for n in range(1500):
        for m in range(n,n+6):
            controls+=actual_packets(n,m)
    rng=random.Random(677)
    blocks=[block(i) for i in range(1,20001)]
    buckets={}
    for B in blocks:
        z=0
        for c in B['chi']: z^=c
        buckets.setdefault((B['maxe'],z),[]).append(B)
    states={}
    positives=Counter(); negatives=Counter()
    for _ in range(40000):
        lo=rng.choice(blocks)
        z=0
        for c in lo['chi']: z^=c
        hi=rng.choice(buckets[lo['maxe'],z])
        rat=ratios(lo,hi)
        if not rat: continue
        a,b=rat
        ok,rank=solve(system(a,b,lo,hi))
        key=f'{b}/{a}'
        (positives if ok else negatives)[key]+=1
        states.setdefault((key,ok),dict(n=lo['start'],m=hi['start'],rank=rank))
    print(json.dumps(dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          samples='sampled starts satisfy 2,3 maximum valuations, ratio of smooth products, and equality of total rough-part characters modulo 24, not the full product equation',
                          actual_controls=controls,passed=dict(positives),rejected=dict(negatives),
                          examples=[dict(ratio=k,passed=t,**v) for (k,t),v in states.items()]),indent=2))

if __name__=='__main__':main()
