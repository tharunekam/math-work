"""Directed factorial enclosures for all 26 remaining all-height adjacent triple templates."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from math import factorial
import json

LIMIT=13_333_335
BITS=90
PREFIX=128
UNIT=1<<BITS


def elementary(values):
    a=[1]
    for v in values:
        a.append(0)
        for i in range(len(a)-1,0,-1):
            a[i]+=v*a[i-1]
    return a


def moment(d,exponents):
    return sum(x*factorial(d+i-1)//factorial(d-1)
               for i,x in enumerate(elementary([1<<e for e in exponents])))


def prefix(target):
    ordinary=[]
    while (delta:=target-moment(1,ordinary)):
        e=(abs(delta)&-abs(delta)).bit_length()-1
        if e>PREFIX:
            break
        assert not ordinary or e>ordinary[-1]
        ordinary.append(e)
    assert (target-moment(1,ordinary))%(1<<(PREFIX+1)) == 0
    return ordinary


def normalized(m,coefficients):
    den=1
    result=F(1)
    for i in range(1,len(coefficients)):
        den*=m-i+1
        result+=coefficients[i]/den
    return result


def certificate():
    rows=[]
    for a in range(1,14):
        for base in ([a],[a,a+1]):
            ordinary=prefix(moment(3,base))
            tail=elementary([F(1,1<<e) for e in base])
            center=60*normalized(5,tail)
            coeff=elementary([F(1,1<<e) for e in ordinary])
            for shift in (5,6):
                exact=center/(1<<shift)
                lo=(exact*UNIT).__floor__()
                hi=(exact*UNIT).__ceil__()+1
                rows.append((lo,hi,base,ordinary,coeff,shift))
    rows.sort(key=lambda z:z[0])
    lows=[r[0] for r in rows]
    lower=upper=UNIT
    candidates=0
    tested=0
    hits=[]
    rows_checked={}
    smallest_margin=None
    for m in range(2,LIMIT+1):
        l=lower*m
        u=upper*m
        shift=l.bit_length()-1-BITS
        lower=l>>shift
        upper=(u+(1<<shift)-1)>>shift
        if m<2003 or m%2==0:
            continue
        tested+=1
        # An exceptional interval extends at most two fixed-point units above its floor.
        start=bisect_left(lows,lower-2)
        stop=bisect_right(lows,upper+(upper+m-2)//(m-1))
        for i in range(start,stop):
            rlo,rhi,base,ordinary,coeff,dyadic=rows[i]
            if rhi<lower:
                continue
            candidates+=1
            key=','.join(map(str,base))
            rows_checked[key]=rows_checked.get(key,0)+1
            assert m>=len(ordinary)
            am=normalized(m,coeff)
            lhs_lo=lower*am
            lhs_hi=upper*(am+F(4,m*(1<<PREFIX)))
            margin=max(lhs_lo-rhi,rlo-lhs_hi)
            if margin<=0:
                hits.append([m,base,dyadic])
            else:
                units=margin.__floor__()
                if smallest_margin is None or units<smallest_margin[0]:
                    smallest_margin=[units,m,base,dyadic]
    assert tested==(LIMIT-2003)//2+1
    assert not hits, hits
    return dict(ordinary_limit=LIMIT,bits=BITS,prefix_cut=PREFIX,
                ordinary_orders_tested=tested,coarse_candidates=candidates,
                positive_last_interval_width=upper-lower,
                smallest_separation_units_and_case=smallest_margin,
                coarse_counts_by_base=dict(sorted(rows_checked.items())),
                remaining=hits)


if __name__=='__main__':
    print(json.dumps(certificate(),sort_keys=True,indent=2))
