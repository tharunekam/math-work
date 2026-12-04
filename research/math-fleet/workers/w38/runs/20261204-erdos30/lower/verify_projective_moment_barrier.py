#!/usr/bin/env python3
"""Exact finite projective examples for the higher-moment proof-method barrier."""
from collections import Counter
from fractions import Fraction
import json


def fraction_json(x):
    return {'numerator':x.numerator,'denominator':x.denominator}


def field(p):
    assert p in (3,5,7)
    squares = {a*a % p for a in range(p)}
    d = next(a for a in range(1,p) if a not in squares)
    q = p*p
    def add(x,y):
        a,b=x%p,x//p
        c,e=y%p,y//p
        return (a+c)%p+p*((b+e)%p)
    def mul(x,y):
        a,b=x%p,x//p
        c,e=y%p,y//p
        return (a*c+d*b*e)%p+p*((a*e+b*c)%p)
    # The nonzero norm proves that every nonzero element has an inverse.
    for x in range(1,q):
        a,b=x%p,x//p
        norm=(a*a-d*b*b)%p
        assert norm
        inv_norm=pow(norm,-1,p)
        inverse=(a*inv_norm)%p+p*((-b*inv_norm)%p)
        assert mul(x,inverse)==1
    return q,d,add,mul


def main():
    reports=[]
    total_lines=0
    for p in (3,5,7):
        q,d,add,mul=field(p)
        v=q*q+q+1
        for m in range(1,p//2+1):
            S={a+p*b for a in range(p) for b in range(m)}
            points={(x,y) for x in range(p) for y in S}
            L=m*q
            assert len(points)==L
            intersections=[]
            for slope in range(q):
                for intercept in range(q):
                    count=sum(add(mul(slope,x),intercept) in S for x in range(p))
                    intersections.append(count)
            for x in range(q):
                intersections.append(len(S) if x<p else 0)
            intersections.append(0)  # line at infinity
            total_lines+=len(intersections)
            assert len(intersections)==v
            histogram=Counter(intersections)
            expected=Counter()
            expected[m]+=q*(q-p)
            expected[p]+=m*q
            expected[m*p]+=p
            expected[0]+=p*(q-m*p)+q-p+1
            assert histogram==expected
            assert sum(intersections)==(q+1)*L
            assert sum(z*(z-1) for z in intersections)==L*(L-1)
            mu=Fraction((q+1)*L,v)
            variance=sum((Fraction(z)-mu)**2 for z in intersections)/v
            fourth=sum((Fraction(z)-mu)**4 for z in intersections)/v
            assert variance==Fraction(q*L*(v-L),v*v)
            exact_lower=Fraction(m*q,v)*(p-mu)**4
            simple_lower=Fraction(m*q,32)
            assert fourth>=exact_lower>=simple_lower
            assert histogram[0]>=q*(p-m)
            reports.append({'q':q,'subfield_size':p,'cosets_selected':m,
                            'quadratic_nonsquare_d':d,'point_count':L,
                            'projective_lines_checked':v,
                            'line_intersection_histogram':dict(sorted(histogram.items())),
                            'mean':fraction_json(mu),'variance':fraction_json(variance),
                            'fourth_central_moment':fraction_json(fourth),
                            'fourth_moment_lower_from_size_p_lines':fraction_json(exact_lower),
                            'fourth_moment_simple_lower_mq_over_32':fraction_json(simple_lower),
                            'fourth_moment_over_m_squared':fraction_json(fourth/(m*m))})
    print(json.dumps({'status':'PASS','arithmetic':'exact integer and rational arithmetic only',
                     'scope':'Six explicitly constructed affine point sets in PG(2,q), with q=9,25,49; every projective line checked.',
                     'total_projective_line_checks':total_lines,'reports':reports,
                     'limitation':'These sets are not asserted to be consecutive Singer-orbit intervals. The example rules out deriving the required uniform centered moments from generic projective incidence alone.'},indent=2))


if __name__=='__main__':
    main()
