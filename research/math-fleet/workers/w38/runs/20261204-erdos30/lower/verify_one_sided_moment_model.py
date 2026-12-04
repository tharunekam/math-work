#!/usr/bin/env python3
"""Exact scalar histogram, not a claimed projective/Singer realization."""
from collections import Counter
from fractions import Fraction
from math import isqrt
import json


def integer_bracket(x):
    return {'floor':x.numerator//x.denominator,
            'ceiling':-((-x.numerator)//x.denominator),
            'exactly_integral':x.denominator==1}


def model(q,r):
    assert r>=16 and r%2==0 and q>=16*r*r
    v=q*q+q+1
    n=q+1
    m=3*r//2
    d=r//2
    L=m*q
    b=q*r//2+1
    a=isqrt(3*r)
    if a*a<3*r:a+=1
    V=m*q*q-m*m*q+m*m
    V0=b*d*(d+1)+m
    assert V>=V0 and (V-V0)%2==0
    R=(V-V0)//2
    t,u=divmod(R,a*a)
    histogram=Counter()
    histogram[r]+=b
    histogram[m+1]+=b*d+u
    histogram[m-1]+=m+u
    histogram[m+a]+=t
    histogram[m-a]+=t
    used=sum(histogram.values())
    assert used<=v
    histogram[m]+=v-used
    histogram=Counter({z:c for z,c in histogram.items() if c})
    assert sum(histogram.values())==v
    assert all(c>=0 for c in histogram.values())
    assert min(histogram)==r and max(histogram)==m+a<=2*r
    assert sum(z*c for z,c in histogram.items())==n*L
    assert sum(z*(z-1)*c for z,c in histogram.items())==L*(L-1)
    mu=Fraction(n*L,v)
    assert mu==m-Fraction(m,v)
    moments=[]
    for j in range(1,5):
        moment=sum(c*(Fraction(z)-mu)**(2*j) for z,c in histogram.items())/v
        upper=9**j*r**j+Fraction(r**(2*j+1),q)
        assert moment<=upper
        if j==1:assert moment==Fraction(q*L*(v-L),v*v)
        if j<=3:
            assert r**4<=q
            assert moment<=(9**j+1)*r**j
        moments.append({'degree':2*j,'normalized_by_r_power':j,
                        'exact_integer_bracket':integer_bracket(moment/r**j)})
    negative_eighth=sum(c*max(Fraction(0),mu-z)**8 for z,c in histogram.items())/v
    assert negative_eighth>=Fraction(r**9,4**9*q)
    return {'q':q,'r':r,'v':v,'window_length_L':L,'center_m':m,'offset_a':a,
            'histogram':dict(sorted(histogram.items())),
            'deficient_entries_at_r':histogram[r],
            'required_subwindow_count_qr_over_2_plus_1':b,
            'exact_first_and_second_factorial_moments_verified':True,
            'absolute_centered_moments':moments,
            'negative_eighth_over_r_fourth':integer_bracket(negative_eighth/r**4),
            'r_fourth_over_q':{'numerator':Fraction(r**4,q).numerator,'denominator':Fraction(r**4,q).denominator},
            'r_fifth_over_q':{'numerator':Fraction(r**5,q).numerator,'denominator':Fraction(r**5,q).denominator}}


def main():
    reports=[]
    for h in (1,2,4,8,16):
        reports.append(dict(model(2**(32*h),2**(7*h)),h=h))
    print(json.dumps({'status':'PASS','arithmetic':'exact integer and rational arithmetic only',
                     'scope':'Five scalar histograms with the stated exact first two Singer-parameter moments and high lower-tail eighth moment.',
                     'reports':reports,
                     'limitation':'No histogram is claimed to be realized by projective incidences, an actual cyclic window-count sequence, or a Singer interval.'},indent=2))


if __name__=='__main__':
    main()
