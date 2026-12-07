"""Verify the high-word decoder identity and omission bounds using exact integers."""
from fractions import Fraction
from itertools import combinations
import json


def moment(d, marks):
    row = [1]*(len(marks)+1)
    for e in marks:
        row = [row[i]+((d+i)*row[i+1]<<e) for i in range(len(row)-1)]
    return row[0]


def decode(A,prec):
    mod = 1 << prec
    rows = [1]*(prec+3)
    exponents=[]
    for e in range(1,prec):
        if ((A-rows[0])>>e)&1:
            exponents.append(e)
            rows=[(rows[i]+((i+1)*rows[i+1]<<e))%mod for i in range(len(rows)-1)]
    return exponents


limit = 96
tests = 0
min_gap = 1000
bases = 0
genuine=[]
for f in range(1,256):
    B = [e for e in range(1,9) if f & (1<<(e-1))]
    A = moment(3,B)
    Dfixed = 3*moment(4,B)
    bits = decode(A,2*limit)
    bases += 1
    for H in bits:
        if H>limit or H<=max(B):
            continue
        low=[e for e in bits if e<H]
        j=len(low)
        L=moment(1,low)
        if L<=A or j<2: continue
        assert (L-A)%(1<<H)==0
        D=(L-A)>>H
        assert D%2==1
        G=moment(2,low)
        delta=Fraction((j+1)*L-G,L)
        assert Fraction(1,2*j*(1<<min(low))) <=delta<=Fraction(j,(j-1)**2)
        M=1<<H
        target=(-D*pow(G,-1,M))%M
        actual=sum(1<<(e-H) for e in bits if H<=e<2*H)
        assert target==actual
        # The true fixed D from the selected exceptional base is never inferred
        # from this test; report any coincidences separately.
        if D==Dfixed: genuine.append([B,H,low])
        tests+=1
        min_gap=min(min_gap,H-max(low))
print(json.dumps(dict(exceptional_bases=bases,precision=limit,exact_high_word_and_omission_checks=tests,
    minimum_observed_last_gap=min_gap,actual_fixed_D_matches=genuine,
    note="Block algebra tested for the odd D actually determined by each numerical prefix."),indent=2))
