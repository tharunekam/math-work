"""Classify five-site, three-distance arrangements over Q(sqrt(-3)) in general position.

The exact Euclidean and Q(sqrt(-3)) tests reduce to signed areas/Gram entries.
"""
from itertools import combinations,permutations,product
from functools import lru_cache
from math import isqrt
from fractions import Fraction as Fr
import json
import sympy as S

x,y=S.symbols('x y')
edges=list(combinations(range(5),2))
idx={e:k for k,e in enumerate(edges)}
perms=[tuple(idx[tuple(sorted((p[i],p[j])))] for i,j in edges) for p in permutations(range(5))]
triangles=list(combinations(range(5),3))
def canonical_colors(word):
    colors={};out=[]
    for q in word:
        colors.setdefault(q,len(colors));out.append(colors[q])
    return tuple(out)
def representatives():
    seen=set()
    for w in product(range(3),repeat=10):
        if len(set(w))!=3 or w!=canonical_colors(w) or w in seen:continue
        seen.update(canonical_colors([w[i] for i in p]) for p in perms)
        yield w

def distance_to(i,j,w):
    return w[idx[tuple(sorted((i,j)))]]
def four_edges(indices,w):
    return tuple(distance_to(i,j,w) for i,j in combinations(indices,2))
@lru_cache(None)
def determinant(labels):
    a,b,c,d,e,f=[(1,x,y)[k] for k in labels]
    U=a+b-d;V=a+c-e;W=b+c-f
    return S.Poly(8*a*b*c+2*U*V*W-2*a*W*W-2*b*V*V-2*c*U*U,x,y,domain=S.QQ)

def heron(a,b,c):return 2*(a*b+b*c+c*a)-a*a-b*b-c*c
def degenerate_factors(w):
    factors=[x,y,x-1,y-1,x-y]
    for tri in triangles:
        a,b,c=[(1,x,y)[k] for k in four_edges(tri,w)]
        factors.append(heron(a,b,c))
    return [S.Poly(f,x,y) for f in factors]
def root_cells(w):
    polys=list({determinant(four_edges(v,w)) for v in combinations(range(5),4)})
    polys=[p for p in polys if not p.is_zero]
    if not polys:return [],['unconstrained']
    h=polys[0]
    for a in polys[1:]:h=h.gcd(a)
    curves=[]
    if h.total_degree()>0:
        forbidden=degenerate_factors(w)
        for f,n in h.factor_list()[1]:
            if not any(p.rem(f).is_zero for p in forbidden):curves.append(str(f.as_expr()))
        polys=[p.exquo(h) for p in polys]
    if any(p.total_degree()==0 for p in polys):return [],curves
    G=S.groebner([p.as_expr() for p in polys],x,y,domain=S.QQ,order='lex')
    gy=next((p for p in G.polys if p.degree(x)==0),None)
    if gy is None: return [],curves+['nonfinite']
    yy=S.Poly(gy.as_expr(),y,domain=S.QQ).ground_roots();points=[]
    for Y in yy:
        if Y<=0 or Y==1:continue
        row=[S.Poly(p.as_expr().subs(y,Y),x,domain=S.QQ) for p in G.polys]
        q=row[0]
        for p in row[1:]:q=q.gcd(p)
        if q.is_zero:
            curves.append(f'y={Y}')
            continue
        for X in q.ground_roots():
            if X>0 and X!=1 and X!=Y:points.append((Fr(X),Fr(Y)))
    return points,curves

def sqr(q):
    if q<0:return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return Fr(a,b) if a*a==q.numerator and b*b==q.denominator else None

def realize(w,X,Y):
    d=lambda i,j:(Fr(1),X,Y)[distance_to(i,j,w)]
    # This fixed edge was assigned label 0=1 by color normalization.
    assert d(0,1)==1
    def h(i,j,k):return heron(d(i,j),d(i,k),d(j,k))
    if any(h(*v)<=0 for v in triangles):return []
    # Fix 0,1 as the first two complex points. K requires imaginary part
    # sqrt(3) times a rational, and conversely these coordinates suffice.
    coords=[(Fr(0),Fr(0)),(Fr(1),Fr(0))]
    options=[]
    for i in range(2,5):
        a=(d(0,i)-d(1,i)+1)/2
        b=sqr((d(0,i)-a*a)/3)
        if b is None:return []
        options.append((a,b))
    for signs in product((1,-1),repeat=2):
        V=coords+[(a,s*b) for s,(a,b) in zip((1,)+signs,options)]
        if all((V[i][0]-V[j][0])**2+3*(V[i][1]-V[j][1])**2==d(i,j) for i,j in edges):return V
    return []

def key(w,X,Y):
    vals=[(Fr(1),X,Y)[q] for q in w];m=min(vals)
    return min(tuple(vals[i]/m for i in p) for p in perms)

def main():
    ns=0;curves=[];rational=0;feasible=0;shapes={}
    for w in representatives():
        ns+=1
        points,cp=root_cells(w)
        if cp:curves.append({'word':w,'curves':cp})
        rational+=len(points)
        for X,Y in points:
            V=realize(w,X,Y)
            if not V:continue
            feasible+=1;k=key(w,X,Y)
            shapes.setdefault(k,{'word':w,'x':str(X),'y':str(Y),'complex_coordinates_rational_and_sqrt3_parts':[[str(c) for c in site] for site in V]})
    print(json.dumps({'canonical_labelings':ns,'remaining_curve_components':curves,'positive_distinct_rational_palette_candidates':rational,'K_realizations_before_shape_deduplication':feasible,'shapes':[{'distance_matrix_key':list(map(str,k)),**v} for k,v in sorted(shapes.items())]},sort_keys=True))
if __name__=='__main__':main()
