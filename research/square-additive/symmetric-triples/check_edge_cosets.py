"""Independent unfiltered rational check of the modular coset search on a small box."""
import json
from fractions import Fraction as F
from itertools import product
from math import isqrt,prod
from pathlib import Path

def root(q):
    q=F(q)
    if q<0:return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

def add(P,Q,a2,a4):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u:
        if y+v==0:return None
        k=(3*x*x+2*a2*x+a4)/(2*y)
    else:k=(y-v)/(x-u)
    z=k*k-a2-x-u
    return (z,k*(x-z)-y)

def main():
    import argparse
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('points',type=Path);ap.add_argument('result',type=Path)
    ap.add_argument('output',type=Path);args=ap.parse_args();d=json.loads(args.result.read_bytes())
    chart=json.loads(args.points.read_bytes())['charts'][0];A=[F(2*w*w) for w in chart['z']]
    a2=sum(A);a4=sum(A[i]*A[j] for i,j in ((0,1),(0,2),(1,2)))
    def op(p,q):return add(p,q,a2,a4)
    def lift(x):return (x,prod(root(x+b) for b in A))
    def neg(p):return (p[0],-p[1]) if p else None
    def mult(p,k):
        acc=None
        for _ in range(abs(k)):acc=op(acc,p if k>=0 else neg(p))
        return acc
    sup=list(map(lift,A));extra=list(map(lift,set(map(F,chart['points']))-set(A)))
    centers={None};gen=[None]+extra+list(map(neg,extra))
    for _ in range(d['max_additional_points']):centers={op(x,y) for x in centers for y in gen}
    B=d['coefficient_bound'];coords=set()
    for c in product(range(-B,B+1),repeat=3):
        far=op(op(mult(sup[0],c[0]),mult(sup[1],c[1])),mult(sup[2],c[2]))
        for ctr in centers:
            P=op(ctr,far)
            if P is not None:coords.add(P[0])
    edge=list(map(F,d['edge']));counts=[]
    for j,e in enumerate(edge):
        actual={x for x in coords if root(x+e) is not None}
        assert actual==set(A)|{edge[1-j]}|set(map(F,d['additional_neighbors'][j]))
        counts.append(len(actual))
    assert len(centers)*(2*B+1)**3==d['translations']
    result={'translations':d['translations'],'distinct_abscissas':len(coords),'neighbor_counts':counts,
            'all_three_square_checks':sum(root(x+s) is not None for x in coords for s in A)}
    assert result['all_three_square_checks']==3*len(coords)
    args.output.write_text(json.dumps(result,indent=2)+'\n');print(result)
if __name__=='__main__':main()
