"""Exact quadratic abscissas over the two-singleton conic for fixed labels."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
from affine_sections import square

def roots(a,b,c):
    if not a:
        return None if not b and not c else [] if not b else [-c/b]
    disc=b*b-4*a*c
    if not square(disc):return []
    s=F(isqrt(disc.numerator),isqrt(disc.denominator))
    return sorted({(-b+s)/(2*a),(-b-s)/(2*a)})

def line_through(first,second):
    s,x=first;t,y=second
    if s==t:return None
    q=(y-x)/(t-s)
    return (s,t,q,x-q*s)

def interpolate_line(line,p):
    s,t,q,c=line
    return p,q-p*(s+t),c+p*s*t

def quotient_discriminant(R,k,s):
    p,q,r=R
    B=q+p*(s-k)
    C=r-q*k+s*B
    assert (s-k)*(p*s*s+q*s+r)+k*k==0
    return B*B-4*p*C

def candidates(K,marks):
    out=set();patterns=Counter()
    for mark_index in marks:
        x=sum(K)-K[mark_index]
        h=K[mark_index]-K[mark_index]**2/x
        for i,k in enumerate(K):
            if h==k:continue
            point=(h,k*k/(k-h))
            j,l=[idx for idx in range(3) if idx!=i]
            # A single collision. Isolate its third cubic at h.
            if K[j]+K[l]:
                edge=(K[j]*K[l]/(K[j]+K[l]),K[j]+K[l])
                line=line_through(point,edge)
                if line:
                    disc_polys=[]
                    for n,s in [(i,h),(j,edge[0]),(l,edge[0])]:
                        val=[quotient_discriminant(interpolate_line(line,F(t)),K[n],s) for t in (0,1,-1)]
                        d0,dp,dm=val
                        disc_polys.append(((dp+dm)/2-d0,(dp-dm)/2,d0))
                    admissible=None
                    for a,b,c in disc_polys:
                        r=roots(a,b,c)
                        if r is not None:
                            admissible=set(r) if admissible is None else admissible.intersection(r)
                    # For a varying lambda the highest discriminant term after
                    # removing the collision root is the square of a difference
                    # between two fixed roots. They cannot coincide for both ends.
                    assert admissible is not None
                    patterns['singlePencils']+=1
                    for p in admissible:
                        if p and square(p/x):
                            out.add((mark_index,*interpolate_line(line,p)))
            # Two collisions, center at i. A single cubic contains all three roots.
            if k+K[j] and k+K[l]:
                sj=k*K[j]/(k+K[j]);sl=k*K[l]/(k+K[l])
                line=line_through((sj,k+K[j]),(sl,k+K[l]))
                assert line is not None
                s,t,q,c=line
                if h in (s,t):continue
                p=(point[1]-q*h-c)/((h-s)*(h-t))
                R=interpolate_line(line,p)
                patterns['starInterpolants']+=1
                if p and square(p/x) and quotient_discriminant(R,K[j],sj)==0 and quotient_discriminant(R,K[l],sl)==0:
                    out.add((mark_index,*R))
    return sorted(out),patterns

def verify(K,marked,R):
    # Independently factor all cubics over QQ via SymPy, including constants.
    import sympy as S
    t=S.Symbol('d')
    p,q,r=R; x=p*t*t+q*t+r
    f=S.prod(k*k+(t-k)*x for k in K)
    z=sum(K)-K[marked];h=K[marked]-K[marked]**2/z
    lc,fs=S.factor_list(f*z*(t-h))
    return square(F(lc)) and all(e%2==0 for _,e in fs)

def main():
    here=Path(__file__).resolve().parent
    seeds=json.loads((here.parents[1]/'mo511399'/'three-pair-sums'/'seed-models.json').read_text())
    source=set()
    for row in seeds:
        for M,d,ks,mask in row['sources']:
            source.add((tuple(F(k,M) for k in ks),tuple(i for i in range(3) if mask&(1<<i))))
    source.add(((F(3),F(67),F(84)),(1,2)))
    hits=[];total=Counter()
    for K,m in sorted(source):
        found,stats=candidates(K,m);total.update(stats)
        for i,*R in found:
            assert verify(K,i,R)
            hits.append(dict(K=list(map(str,K)),marks=m,branch=i,R=list(map(str,R))))
    print(json.dumps(dict(presentations=len(source),patterns=total,sections=hits),indent=2))
if __name__=='__main__':main()
