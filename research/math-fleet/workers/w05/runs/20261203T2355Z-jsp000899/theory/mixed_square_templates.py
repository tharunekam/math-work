"""Exact rank-two palette test for a Minkowski sum of two oriented squares.

The coefficient vectors encode positive pair labels as squared lengths in the
variables (1,Re(t),Im(t),|t|²). The test covers all nonrational full-size sets.
"""
from itertools import combinations,product
from math import gcd
from collections import Counter
import json


PAIRS=tuple(combinations(range(4),2))
TRIPLES=tuple(combinations(range(4),3))

def normalize(v):
    g=gcd(*v)
    if not g:return v
    q=tuple(u//g for u in v)
    return q if next(u for u in q if u)<0 else tuple(-u for u in q)

def wedge(A,B):
    return tuple(A[i]*B[j]-A[j]*B[i] for i,j in PAIRS)

def coset(A,plucker):
    W=dict(zip(PAIRS,plucker))
    return tuple(W[i,j]*A[k]-W[i,k]*A[j]+W[j,k]*A[i] for i,j,k in TRIPLES)

def analyse(coefficients):
    normals={normalize(tuple(x-y for x,y in zip(v,w))) for v,w in combinations(coefficients,2)}
    spaces={normalize(wedge(h,k)) for h,k in combinations(normals,2)}
    rank1=Counter(len({wedge(v,h) for v in coefficients}) for h in normals)
    rank2=Counter(len({coset(v,W) for v in coefficients}) for W in spaces if any(W))
    return len(coefficients),len(normals),rank1,rank2

def squared_profile(a,b,c,d):
    return a*a+b*b,2*(a*c+b*d),2*(b*c-a*d),c*c+d*d

if __name__=='__main__':
    D={squared_profile(a,b,c,d) for a,b,c,d in product((-1,0,1), repeat=4) if (a,b,c,d)!=(0,0,0,0)}
    m,h,r1,r2=analyse(D)
    print(json.dumps({'forms':m,'collision_planes':h,'rank1_length_count_histogram':dict(r1),'rank2_length_count_histogram':dict(r2)},sort_keys=True))

# The exact refinement below tests the reality and nondegeneracy of strata, not
# just the coarser unconditional bound above. It uses only the standard library.
from fractions import Fraction as F
from math import isqrt


def line_and_discriminant(a,b):
    # Set the free coordinate to T, solve the other two using a nonzero minor.
    for i,j in combinations((1,2,3),2):
        d=a[i]*b[j]-a[j]*b[i]
        if d: break
    else: return None,[]
    k=6-i-j
    base=[F(1),F(0),F(0),F(0)];dir=[F(0)]*4;dir[k]=F(1)
    for w,h in ((base,0),(dir,k)):
        w[i]=F(a[j]*b[h]-a[h]*b[j],d);w[j]=F(b[i]*a[h]-a[i]*b[h],d)
    c=base[1]**2+base[2]**2-base[3]
    b1=2*(base[1]*dir[1]+base[2]*dir[2])-dir[3]
    a1=dir[1]**2+dir[2]**2
    def point(T): return tuple(p+T*q for p,q in zip(base,dir))
    if not a1:
        assert b1
        return None,[point(-c/b1)]
    D=b1*b1-4*a1*c
    if D<0: return None,[]
    A,B=isqrt(D.numerator),isqrt(D.denominator)
    if A*A==D.numerator and B*B==D.denominator:
        return None,[point((-b1+root)/(2*a1)) for root in {F(A,B),-F(A,B)}]
    return dict(base=list(map(str,base)),direction=list(map(str,dir)),quadratic=list(map(str,(a1,b1,c)))),[]


def determinant_profile(u,v):
    a,b,c,d=u;e,f,g,h=v
    return (a*f-b*e,a*h-b*g+c*f-d*e,a*g+b*h-c*e-d*f,c*h-d*g)


def exact_square_search():
    def subtract(x,y):return tuple(u-v for u,v in zip(x,y))
    D={squared_profile(*w) for w in product((-1,0,1),repeat=4) if any(w)}
    sites=list(product((0,1),repeat=4))
    forbidden={normalize(determinant_profile(subtract(x,z),subtract(y,z))) for x,y,z in combinations(sites,3)}
    assert (0,0,0,0) not in forbidden
    N={normalize(subtract(p,q)) for p,q in combinations(D,2)}
    spaces={normalize(wedge(h,k)):(h,k) for h,k in combinations(N,2)}
    irrational=Counter(); self_examples={}; rational=set()
    for W,(a,b) in spaces.items():
        if any(not any(coset(v,W)) for v in forbidden):continue
        line,points=line_and_discriminant(a,b)
        rational.update(points)
        if line is None:continue
        n=len({coset(v,W) for v in D});irrational[n]+=1
        self_examples.setdefault(n,line)
    rational_hist=Counter(); examples={}
    for p in rational:
        dot=lambda f:sum(a*b for a,b in zip(p,f))
        if any(not dot(f) for f in forbidden):continue
        n=len({dot(v) for v in D}); rational_hist[n]+=1;examples.setdefault(n,[str(F(t,p[0])) for t in p])
    return {'rank2_real_irrational_general_position_lines':dict(irrational),
            'rank2_minimum_example':self_examples[min(irrational)] if irrational else None,
            'rational_points_remaining_after_line_level_collinearity_pruning':len(rational),
            'rank_at_least_two_rational_general_position_parameters':dict(rational_hist),
            'rational_minimum_example':examples[min(rational_hist)] if rational_hist else None,
            'noncollinearity_constraint_profiles':len(forbidden)}


if __name__=='__main__':
    print(json.dumps(exact_square_search(),sort_keys=True))


def check_minimizer():
    # Multiply the sites by four and store m+n sqrt(15) as (m,n).
    sites=[((4*a-5*c-3*d,c+d),(4*b+3*c-5*d,-c+d))
           for a,b,c,d in product((0,1),repeat=4)]
    def sub(x,y):return x[0]-y[0],x[1]-y[1]
    def add(x,y):return x[0]+y[0],x[1]+y[1]
    def mul(x,y):return x[0]*y[0]+15*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def diff(a,b):return sub(a[0],b[0]),sub(a[1],b[1])
    assert len(set(sites))==16
    lengths=set()
    for a,b in combinations(sites,2):
        x,y=diff(a,b);lengths.add(add(mul(x,x),mul(y,y)))
    assert len(lengths)==13
    for a,b,c in combinations(sites,3):
        x,y=diff(a,b);v,w=diff(a,c);assert mul(x,w)!=mul(y,v)
    return sorted(lengths)


if __name__=='__main__':
    print(json.dumps({'explicit_witness_squared_lengths_after_scaling_coordinates_by_four':check_minimizer()}))
