#!/usr/bin/env python3
"""Verify every dual certificate and the q=7 compression with integer arithmetic."""
from fractions import Fraction
from itertools import accumulate, combinations
from math import gcd
import json
from pathlib import Path

from verify_bose_window_gain import binary_set, prime_set


def field9():
    # F_81 with a primitive root chosen as T. The complete cycle certifies
    # irreducibility and primitivity, without any trusted field library.
    powers = None
    places = (1,3,9,27)
    for low in range(1,81):
        if low%3==0:
            continue
        coeff=[(low//v)%3 for v in places]
        a = [1]
        x = 3
        while x != 1 and len(a) < 81:
            a.append(x)
            shifted = 3*x%81
            x = sum(((shifted//v-(a[-1]//27)*c)%3)*v for v,c in zip(places,coeff))
        if x==1 and sorted(a)==list(range(1,81)):
            powers=a
            break
    assert powers
    subfield=[0]+powers[::10]
    log={x:i for i,x in enumerate(powers)}
    return sorted(log[sum(((3//v+y//v)%3)*v for v in places)] for y in subfield)


def edges(marks):
    result=sorted(combinations(range(len(marks)),2),key=lambda e:marks[e[1]]-marks[e[0]])
    lengths=[marks[j]-marks[i] for i,j in result]
    assert all(b>a for a,b in zip([0]+lengths[:-1],lengths))
    return result


def linearization(s,m,u,t):
    return sorted((u*z-t)%m for z in s)


def key(marks):
    g=tuple(y-x for x,y in zip(marks,marks[1:]))
    return min(g,g[::-1])


def dual(marks,den,weights):
    order=edges(marks)
    assert den>0 and all(1<=j<=len(order) and a>0 for j,a in weights)
    assert len({j for j,a in weights})==len(weights)
    # For the jth transition of sorted lengths, subtract the previous edge
    # incidence vector from the current one. At j=1 the previous vector is 0.
    coeff=[0]*(len(marks)-1)
    for j,a in weights:
        for k in range(*order[j-1]):
            coeff[k]+=a
        if j>1:
            for k in range(*order[j-2]):
                coeff[k]-=a
    residual=[den-x for x in coeff]
    assert all(x>=0 for x in residual)
    return Fraction(sum(a for _,a in weights)+sum(residual),den),residual


def check(record):
    q=record['q']
    m=q*q-1
    if q in (8,16):
        expected=binary_set(q,{8:67,16:285}[q])
    elif q==9:
        expected=field9()
    else:
        expected=prime_set(q)
    s=record['parent']
    assert s==expected
    assert sorted((z-w)%m for z in s for w in s if z!=w)==[d for d in range(1,m) if d%(q+1)]
    wanted=set()
    best_crop=m
    unit_count=0
    for u in range(1,m):
        if gcd(u,m)!=1:
            continue
        unit_count+=1
        for z in s:
            marks=linearization(s,m,u,(u*z)%m)
            keys=key(marks)
            wanted.add(keys)
            best_crop=min(best_crop,marks[-1])
    assert best_crop==record['exact_affine_crop_span']
    covered=set()
    lower=m
    for u,t,den,weights in record['entries']:
        assert gcd(u,m)==1
        marks=linearization(s,m,u,t)
        assert marks[0]==0
        k=key(marks)
        assert k not in covered
        covered.add(k)
        value,_=dual(marks,den,weights)
        lower=min(value,lower)
    assert covered==wanted
    assert lower==Fraction(*record['minimum_dual_bound'])
    upper=best_crop
    witness=None
    if q==7:
        old=linearization(s,m,11,11)
        new=[0,4,9,15,22,23,25]
        assert old==[0,7,17,28,42,43,46] and edges(new)==edges(old)
        weights=[[1,10],[2,5],[4,5],[5,2],[10,2],[11,1]]
        independent,residual=dual(old,1,weights)
        assert independent==25 and residual==[0]*6
        witness=dict(unit=11,anchor=11,source=old,integer_marks=new,
                     ordered_positive_lengths=[new[j]-new[i] for i,j in edges(new)],
                     independent_dual=weights)
        upper=min(upper,new[-1])
    assert lower==upper
    return dict(q=q,unit_multipliers=unit_count,unit_anchor_pairs=unit_count*q,
                reversal_reduced_chambers=len(wanted),exact_affine_crop_span=best_crop,
                exact_global_chamber_span=upper,improvement=best_crop-upper,
                **({'witness':witness} if witness else {}))


if __name__=='__main__':
    path=Path(__file__).with_name('bose-chamber-duals.json')
    report=[check(r) for r in json.loads(path.read_text())]
    print(json.dumps(dict(status="PASS",arithmetic="exact integer and rational arithmetic",
                          scope="All affine linearizations of each listed Bose parent, and "
                                "all real gap vectors with unit separation in their edge orders.",
                          reports=report),indent=2))
