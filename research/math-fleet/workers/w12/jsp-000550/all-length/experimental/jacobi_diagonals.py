#!/usr/bin/env python3
"""Test the oriented Jacobi system for the ten rows/columns and both diagonals."""
import hashlib
import json
import math
import random
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import jacobi_cells as jc
from verify_jacobi_controls import jacobi
from verify_jacobi_system import PAIR

OFFSETS = tuple(range(-2, 3))
NODES = [(i, j) for i in range(5) for j in range(5)]
COEFFS = (24, -6, 4, -6, 24)
RATIOS = ((1,2), (1,3), (1,4), (1,6), (1,12), (2,3), (3,4))


def val(x, p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def curve(x):
    return x * (x*x - 1) * (x*x - 4)


def crt(x, m, y, n):
    return (x + m * ((y - x) * pow(m, -1, n) % n)) % (m*n)


def local_pair(a, b, i, j, p, E=7, digits=10):
    x = -OFFSETS[i] + p**E
    def power(u):
        return a * curve(-OFFSETS[j] + p**E * u) - b * curve(x)
    total = E + val(a * COEFFS[j], p)
    if total != E + val(b * COEFFS[i], p):
        return None
    u = 0
    for r in range(digits):
        u = next(t for c in range(p) if power(t := u + c * p**r) % p**(total+r+1) == 0)
    return x, -OFFSETS[j] + u*p**E, p**(E+digits)


def assemble(a, b, data):
    X=Y=0
    modulus=1
    for x, y, q in data:
        X=crt(X,modulus,x,q)
        Y=crt(Y,modulus,y,q)
        modulus*=q
    for p in [5,7,11,13]:
        if p == 5 or (b*b-a*a) % p == 0:
            x_bad,y_bad,q_bad=local_pair(a,b,3,2,p,E=2,digits=3)
            X=crt(X,modulus,x_bad,q_bad)
            Y=crt(Y,modulus,y_bad,q_bad)
            modulus*=q_bad
    X+=modulus
    Y+=modulus*(2+(X>=Y+modulus))
    assert Y>X+4
    err=a*curve(Y)-b*curve(X)
    for p in [2,3,5,7,11,13]:
        if p not in (2,3,5) and (b*b-a*a) % p:
            continue
        e,digits=(7,5) if p in (2,3) else (2,2)
        assert max(val(X+t,p) for t in OFFSETS)==e
        assert max(val(Y+t,p) for t in OFFSETS)==e
        assert err % p**(val(b*curve(X),p)+digits)==0
    return X,Y


def make_forms(a,b,x,y,real_packets=None):
    lo,hi=jc.block(x-3),jc.block(y-3)
    forms=[]
    for i in range(5):
        values=[OFFSETS[i]-OFFSETS[g] for g,j in NODES]
        forms.append((f'x{OFFSETS[i]:+}',values,lo['s'][i],lo['A'][i]))
    for j in range(5):
        values=[OFFSETS[j]-OFFSETS[h] for i,h in NODES]
        forms.append((f'y{OFFSETS[j]:+}',values,hi['s'][j],hi['A'][j]))
    for eps in (1,-1):
        z=y-eps*x
        values=[eps*OFFSETS[i]-OFFSETS[j] for i,j in NODES]
        if real_packets:
            rough=math.prod(real_packets[e] for e,z0 in enumerate(values) if z0==0)
            assert z%rough==0
            h=z//rough
        else:
            h,rough,*_=jc.split(z)
            assert math.gcd(z, math.prod(p for p in [5,7,11,13] if (b-eps*a)%p==0))==1
        forms.append((f'y-{eps}x',values,h,rough))
    return forms


def factor_list(a,b,forms):
    values=[b-a,b+a]+[h for _,_,h,_ in forms]
    primes={2,3,5}
    for n in values:
        for p in [2,3,5,7,11,13]:
            if n%p==0:
                primes.add(p)
                while n%p==0:n//=p
        assert n==1
    return [-1]+sorted(primes)


def encode(value,primes):
    value=Fraction(value)
    mask=int(value<0)
    n=abs(value.numerator)*value.denominator
    for bit,p in enumerate(primes[1:],1):
        while n%p==0:
            mask^=1<<bit
            n//=p
    assert n==1
    return mask


def tangent(a,b,e,forms):
    i,j=NODES[e]
    eta=Fraction(b*COEFFS[i],a*COEFFS[j])
    out={}
    for l,(_,values,h,_) in enumerate(forms):
        if values[e]==0:
            slope=1 if l<5 else eta if l<10 else eta-(1 if l==10 else -1)
            out[l]=Fraction(slope,h)
    return out


def stages(a,b,forms,primes,extra_totals=True):
    width=len(primes)
    tangents=[tangent(a,b,e,forms) for e in range(25)]
    support=[[e for e,d in enumerate(values) if d==0] for _,values,_,_ in forms]
    first=[]
    def bit(e,t):
        return encode(t,primes)<<(width*e)
    for l,(_,_,_,rough) in enumerate(forms):
        for z,p in enumerate(primes):
            if z>=3 and not extra_totals:
                continue
            unit=rough
            if z>=3:
                exponent=val(rough,p)
                assert exponent in (0,2)
                unit//=p**exponent
            symbol=jacobi(p,unit)
            assert symbol in (-1,1)
            mask=sum(1<<(width*e+z) for e in support[l])
            first.append((mask<<1)|int(symbol==-1))
    for l,g in combinations(range(len(forms)),2):
        _,vl,hl,Al=forms[l]
        _,vg,hg,Ag=forms[g]
        rhs=(jc.character(Al)&jc.character(Ag))&1
        mask=0
        for e in support[l]:
            if vg[e]: mask^=bit(e,vg[e]*hg)
        for e in support[g]:
            if vl[e]: mask^=bit(e,vl[e]*hl)
        common=set(support[l])&set(support[g])
        assert len(common)<=1
        for e in common:
            mask^=bit(e,-tangents[e][l]/tangents[e][g])
        first.append((mask<<1)|rhs)
    def second(chars):
        rows=[]
        def chi(e,t):
            return (encode(t,primes)&chars[e]).bit_count()%2
        def add(e,nodes,rhs):
            mask=0
            for f in nodes:
                assert e!=f
                if e<f: mask^=1<<PAIR[e,f]
                else:
                    mask^=1<<PAIR[f,e]
                    rhs^=chars[e]&chars[f]&1
            rows.append((mask<<1)|rhs)
        for e in range(25):
            i,j=NODES[e]
            for l,(_,values,h,_) in enumerate(forms):
                if values[e]:
                    add(e,support[l],chi(e,values[e]*h))
                elif l!=i:
                    add(e,set(support[l])^set(support[i]),chi(e,tangents[e][l]/tangents[e][i]))
        return rows
    return first,second


def solve(rows,seed=0):
    pivots={}
    for r in rows:
        while r>1 and r.bit_length() in pivots:
            r^=pivots[r.bit_length()]
        if r==1:return None
        if r:pivots[r.bit_length()]=r
    last=max(pivots)-1
    x=random.Random(seed).getrandbits(last) if seed else 0
    for bit,r in sorted(pivots.items()):
        if (((r>>1)&x).bit_count()^r)&1:x^=1<<(bit-2)
    assert all((((r>>1)&x).bit_count()^r)&1==0 for r in rows)
    return x


def find(a,b,limit=3):
    locs=[[z for i,j in NODES if (z:=local_pair(a,b,i,j,p))] for p in (2,3)]
    tried=0
    allpairs=[(v,w) for v in locs[0] for w in locs[1]]
    random.Random(137).shuffle(allpairs)
    for p2,p3 in allpairs:
        x,y=assemble(a,b,[p2,p3])
        forms=make_forms(a,b,x,y)
        primes=factor_list(a,b,forms)
        first,second=stages(a,b,forms,primes)
        tried+=1
        for seed in range(limit):
            vec=solve(first,seed)
            if vec is None: break
            chars=[(vec>>(len(primes)*e))%2**len(primes) for e in range(25)]
            pair=solve(second(chars))
            if pair is not None:
                return dict(tried=tried,local_centers=[x,y],primes=primes,
                            packet_chars=chars,pair_symbols=hex(pair),orientation_seed=seed)
    return dict(tried=tried,witness=None)


def controls():
    count=0
    for n in [0,4,9,14]:
        m=n+1;x=n+3;y=m+3
        lo,hi=jc.block(n),jc.block(m)
        A,B=math.prod(lo['s']),math.prod(hi['s'])
        d=math.gcd(A,B);a,b=A//d,B//d
        W=[math.gcd(lo['A'][i],hi['A'][j]) for i,j in NODES]
        forms=make_forms(a,b,x,y,W)
        primes=factor_list(a,b,forms)
        chars=[sum((jacobi(p,w)==-1)<<z for z,p in enumerate(primes)) for w in W]
        first,second=stages(a,b,forms,primes,extra_totals=False)
        vec=sum(c<<(len(primes)*e) for e,c in enumerate(chars))
        pair=sum((jacobi(W[f],W[e])==-1)<<z for (e,f),z in PAIR.items())
        assert all((((r>>1)&vec).bit_count()^r)&1==0 for r in first)
        assert all((((r>>1)&pair).bit_count()^r)&1==0 for r in second(chars))
        count+=1
    return count


def main():
    print(json.dumps(dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                          true_overlapping_controls=controls(),
                          models={f'{b}/{a}':find(a,b) for a,b in RATIOS}),indent=2))


if __name__=='__main__':main()
