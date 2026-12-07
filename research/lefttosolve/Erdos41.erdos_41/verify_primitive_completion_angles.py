"""Exact regressions for signed completion, localized Fourier cuts and Fejer charging."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial
import json


def completions(row,h):
    profiles=[]
    for p in range(h+1):
        n=h-p
        labels={}
        repeated=0
        for pos in combinations_with_replacement(row,p):
            for neg in combinations_with_replacement(row,n):
                if set(pos)&set(neg):
                    continue
                d=sum(pos)-sum(neg)
                rep=(pos,neg)
                if d in labels:
                    assert labels[d]==rep
                labels[d]=rep
                repeated+=int(len(set(pos))<p or len(set(neg))<n)
        profiles.append({"positive_slots":p,"negative_slots":n,
                         "proper_labels":len(labels),"rows_with_repetition":repeated})
    return profiles


def check_fixed_slots(row,h):
    """Canonical full rows, for every subset of coordinate slots of size h."""
    sides=list(combinations_with_replacement(row,h))
    records=[(p+n,sum(p)-sum(n)) for p in sides for n in sides if set(p).isdisjoint(n)]
    largest=0
    for fixed in combinations(range(2*h),h):
        unseen_pos=[i for i in range(h) if i not in fixed]
        unseen_neg=[i for i in range(h,2*h) if i not in fixed]
        cert={}
        for values,discrep in records:
            key=(discrep,tuple(values[i] for i in fixed))
            tail=(tuple(values[i] for i in unseen_pos),tuple(values[i] for i in unseen_neg))
            if key in cert:
                assert cert[key]==tail
            cert[key]=tail
        largest=max(largest,len(cert))
    return {"proper_full_rows":len(records),"different_slot_patterns":comb(2*h,h),
            "tested_record_masks":len(records)*comb(2*h,h),"max_keys":largest}


def test_kernel():
    # sinc(pi*x)>=1-pi^2*x^2/6>=1-10*x^2/6 when |x|<=1/2.
    threshold=Fraction(1,16)
    worst=None
    tests=0
    counted_boundary=0
    for B in (32,49,64,127,256):
        for T in range(1,1+B//8):
            for length in (Fraction(1,2*T),Fraction(1,5*T),Fraction(1,13*T)):
                for shift in range(-(B//2),B//2+1):
                    lower=Fraction(0)
                    for d in range(-(T//2),T//2+1):
                        sinc_lower=1-Fraction(10,6)*(d*length)**2
                        w=(1-Fraction(abs(d),T))*sinc_lower
                        k=Fraction(max(0,B-abs(shift-d)),B**2)
                        lower+=w*k
                    ratio=lower*B/T
                    assert ratio>=threshold
                    worst=ratio if worst is None else min(worst,ratio)
                    tests+=1
                    counted_boundary+=int(abs(shift)==B//2)
    return {"centered_product_cases":tests,"outermost_signed_frequencies":counted_boundary,
            "smallest_certified_ratio_to_T_over_B":str(worst)}


def add(p,f,k,x,y):
    a,b=p.get(f,(0,0))
    q=(a+k*x,b+k*y)
    if q==(0,0):
        p.pop(f,None)
    else:
        p[f]=q


def test_prefix_cut(row):
    # Quarter-turn centerings have Gaussian-integer phases; all arithmetic is exact.
    phases=((1,0),(0,-1),(-1,0),(0,1))
    tests=0
    for H in (1,2,3,5,8):
        for centre in range(4):
            q={j:phases[(centre*j)%4] for j in range(-H,H+1)}
            whole={}
            weights=[1+i%3 for i in range(len(row))]
            for a,c in zip(row,weights):
                for j,(x,y) in q.items():
                    add(whole,a+j,c,x,y)
            for t in range(min(row)-H-1,max(row)+H+2):
                actual={f:z for f,z in whole.items() if f<=t}
                expected={}
                for a,c in zip(row,weights):
                    if a<=t:
                        for j,(x,y) in q.items():
                            add(actual,a+j,-c,x,y)
                    if abs(a-t)<=H:
                        for j,(x,y) in q.items():
                            fac=int(j<=t-a)-int(a<=t)
                            add(expected,a+j,c*fac,x,y)
                assert actual==expected
                tests+=1
    return {"translated_prefix_cut_checks":tests,"exact_quarter_turn_centers":4}


def main():
    rows={2:[0,1,4,10],3:[0,3,8,26,43,107,161],4:[0,1,5,25,125,625]}
    result={}
    for h,row in rows.items():
        triples=list(map(sum,combinations_with_replacement(row,h)))
        assert len(triples)==len(set(triples))
        result[str(h)]={"row":row,"completion":completions(row,h),
                        "fixing":check_fixed_slots(row,h)}
    result["kernel"]=test_kernel()
    result["prefix_cut"]=test_prefix_cut(rows[3])
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
