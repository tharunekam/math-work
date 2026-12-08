"""Exact refinement certificates for the repeated-41 support dichotomy."""
from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json

fixed=(3,5,7,13,127,163,1303,3301,3361,8191)
small={41983,131071,166783,541363,671743,524221,1048573,2096893}
medium={262111,524287,1048447}
sieve=tuple(n for n in range(2,2001) if all(n%d for d in range(2,isqrt(n)+1)))
A,B=32,6
scale=10**12
def ceil(n,d):return (n+d-1)//d
def rec(known,anchors,absent,do_record=True):
    ratio=prod(F(q+1,q) for q in fixed+tuple(known))
    required=1-F(2**64+1,2**64)**2*ratio/2
    rows=[];finite=0;tail=F(0)
    for k in range(len(anchors)+1):
        for c in combinations(anchors,k):
            t=prod(c); tail+=F(4,t)*(F(41,40*2**A)+F(1,40*41**(B-1)))
            permitted=[];divisors=[];blocks=[]
            for a in range(1,A+1):
                for b in range(B):
                    p=2**a*41**b*t-1
                    divisor=next((d for d in sieve if d<p and p%d==0),None)
                    if divisor:
                        assert 1<divisor<p and p%divisor==0
                        if do_record:divisors.append(divisor)
                        continue
                    if do_record:divisors.append(0)
                    if p<=18128 or p in known or p in absent:continue
                    if ratio*(p+1)>=2*p:
                        blocks.append(p)
                        continue
                    coeff=34 if p in small else 49 if p in medium else 64
                    permitted.append((ceil(scale*coeff,32*(p-1)),p))
            if c:
                units=max(permitted,default=(0,0))[0]
            else:
                units=sum(u for u,_ in permitted)
            finite+=units
            if do_record:rows.append({'anchors':c,'units':units,'overshoot':blocks,'divisors':divisors})
    upper=finite+ceil(scale*tail.numerator,tail.denominator)
    low=scale*required.numerator//required.denominator
    return {'known':known,'remaining_anchors':anchors,'assumed_absent':absent,'necessary_strict_lower_units':low,'upper_units':upper,'finite_upper_units':finite,'fixed_euler_excess':ratio>=2,'contradiction':upper<low,'rows':rows}

if __name__=='__main__':
    initial=[([26407],[1303,3361,8191,26407],[131071]),
             ([26407,131071],[1303,3361,8191,26407,131071],[166783,262111]),
             ([26407,131071,166783],[3361,8191,26407,131071,166783],[524287]),
             ([26407,131071,262111],[1303,3361,26407,131071,262111],[524287]),
             ([53791],[1303,3301,8191,53791],[41983,107581]),
             ([53791],[1303,3301,8191,53791],[41983,131071])]
    report=[]
    for k,a,z in initial:
        d=rec(k,a,z);report.append(d)
        print(k,z,d['necessary_strict_lower_units'],d['upper_units'],d['contradiction'])
    assert report[0]['contradiction'] and report[1]['contradiction']
    k=fixed+(26407,131071);x,y=166783,262111
    assert prod(F(p+1,p) for p in k+(x,y))>2
    Path(__file__).with_name('interval-refinements.json').write_text(json.dumps(
        {'scale':scale,'finite_rectangle':[[1,A],[0,B-1]],'forest_weight_denominator':32,'excess_pair_after_26407_and_131071':[x,y],'cases':report},separators=(',',':'))+'\n')
