#!/usr/bin/env python3
"""Exact four-cycle engine using the cubic y²=d(d−H)(d+L) and a divisor sieve."""
import os
from fractions import Fraction
from math import isqrt,prod
from pathlib import Path
import subprocess,sys

def primes(limit):
    for p in range(3,limit,2):
        if all(p%i for i in range(3,isqrt(p)+1,2)):yield p

def make_gates(L,H,count):
    pair_cap=max(251,min(2500,100_000_000*8//(4*(isqrt(count)+1))))
    good=[p for p in primes(430) if L*H*(L+H)%p]
    assert len(good)>=35
    data={}
    for p in good:
        squares={i*i%p for i in range(p)}
        data[p]=[x*(x-H)*(x+L)%p in squares for x in range(p)]
    gates=[];cursor=0
    while cursor<len(good):
        group=[good[cursor]];cursor+=1
        if cursor<len(good) and group[0]*good[cursor]<=pair_cap and len(gates)<8:
            group.append(good[cursor]);cursor+=1
        P=prod(group)
        bits=''.join('1' if any(all(data[p][(sign*x)%p] for p in group) for sign in (1,-1)) else '0' for x in range(P))
        gates.append((bits.count('1')/P,P,bits))
    gates.sort()
    return gates

def main():
    native=Path(os.environ.get("FOUR_CYCLE_DIVISOR_ENGINE",Path(__file__).with_name('norm-divisors'))).resolve()
    for line in sys.stdin:
        info=list(map(int,line.split()))
        if not info:continue
        case,L,H,nf=info[:4];fs=info[4:]
        assert len(fs)==3*nf and L and H and L+H
        factors=[(fs[i],fs[i+1]+fs[i+2]) for i in range(0,len(fs),3)]
        assert prod(p**e for p,e in factors)==abs(L*H)
        total=prod(1+e for _,e in factors)
        gates=make_gates(L,H,total)
        raw=f"{len(factors)} {len(gates)}\n"+''.join(f"{p} {e}\n" for p,e in factors)+''.join(f"{p} {v}\n" for _,p,v in gates)
        run=subprocess.run([str(native)],input=raw,capture_output=True,text=True,check=True)
        dlist=list(map(int,run.stdout.split()))
        n,_,c=map(int,run.stderr.split())
        assert n==total and len(dlist)==len(set(dlist))==c
        passed=0
        for D in dlist:
            for d in (-D,D):
                value=d*(d-H)*(d+L)
                if value<=0 or isqrt(value)**2!=value:continue
                r=Fraction(d,H);passed+=1
                print(case,r.numerator,r.denominator)
        print(case,total,passed,file=sys.stderr,flush=True)
if __name__=='__main__':main()
