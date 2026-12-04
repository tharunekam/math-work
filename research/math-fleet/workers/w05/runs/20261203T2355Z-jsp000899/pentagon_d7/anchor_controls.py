"""Symbolically validate the parameterized old circles and directly computed orbit equations."""
import json
import sympy as s
import generic_one as g


def run():
    degrees=[]
    for ci, radius in enumerate(g.A):
        X,Y,d=g.para(ci)
        assert s.expand(g.norm(X-d,Y)-radius*d*d)==0
        u,w=g.withz[ci+1]
        assert s.expand(g.norm(u-1,-w-g.T*(u-1))-radius)==0
        distances=[s.expand(g.norm(X-a*d,Y-b*d)) for a,b in g.withz]
        known=[s.expand(a*d*d) for a in g.A]+distances
        numerators=[]
        for k in (1,2):
            a,b=g.withz[k]
            xx=a*X-b*Y;yy=b*X+(a+g.T*b)*Y
            numerators.append(s.expand(g.norm(X-xx,Y-yy)))
        for a,b in g.withz:
            # Apply complex conjugation then standard complex multiplication.
            cx,cy=X+g.T*Y,-Y
            xx=a*cx-b*cy;yy=b*cx+(a+g.T*b)*cy
            numerators.append(s.expand(g.norm(X-xx,Y-yy)))
        for computed, direct in zip(g.equations(ci),numerators):
            for f,k in zip(computed,known):
                assert s.expand(f-direct+k)==0 and f!=0
                degrees.append(s.degree(f,g.v))
    return {'circle_and_vertical_identities_verified':4,'direct_comparison_polynomials':len(degrees),'degree_histogram':{str(k):degrees.count(k) for k in sorted(set(degrees))}}


if __name__=='__main__':print(json.dumps(run(),indent=2))
