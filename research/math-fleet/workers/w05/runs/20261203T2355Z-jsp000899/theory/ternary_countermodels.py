"""Exact checks of arbitrarily large residue and isosceles-incidence countermodels."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json

def v3(n):
    k=0
    while n%3==0:k+=1;n//=3
    return k
def level(k):
    if k%3:return 0
    if k%2:return 1
    return 2*v3(k)
def step(k,N):
    k%=N
    return min(k,N-k)
def color(k,N):
    j=step(k,N)
    return 1 if j==2 else j
def children(n,N):
    return [3]+[6*3**j for j in range(1+v3(N//6))]
def choose_square_values(N):
    labels=sorted({color(k,N) for k in range(1,N)})
    values={}
    for j,k in enumerate(labels):
        L,U=F(1)+F(j,N),F(1)+F(j+1,N)
        scale=3**level(k);den=1
        while True:
            den*=2
            lower=L*L*den*den/scale;upper=U*U*den*den/scale
            a=isqrt(lower.numerator//lower.denominator)+1
            if a%3==0:a+=1
            if a*a<upper:break
        values[k]=scale*F(a,den)**2
    return values
def is_square(q):
    if q<0:return False
    return isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
def test(N,subset_check=False):
    sq=choose_square_values(N);assert len(sq)==N//2-1
    assert len(set(sq.values()))==len(sq) and all(1<a<4 for a in sq.values())
    for k in range(1,N):assert level(k)==level(color(k,N))
    hist={0:0,1:0,2:0};coords=[]
    # The translations act transitively, so the first endpoint may be fixed to zero.
    for k in range(1,N):
        pins=[p for p in range(1,N) if p!=k and color(p,N)==color(p-k,N)]
        hist[len(pins)]+=1
        expected=(2 if (k%2==0 or step(k,N) in (1,3)) else 0)
        assert len(pins)==expected
        for p in pins:
            assert level(p)==level((p-k)%N)<=level(k)
            if level(p)<level(k):assert (level(p)-level(k))%2==1
            else:
                mod=next(m for m in children(0,N) if k%m)
                assert len({0,p%mod,k%mod})==3
        if len(pins)==2:
            q=(pins[0]-pins[1])%N
            assert (level(k)-level(q))%2==1
            assert is_square(sq[color(k,N)]/(3*sq[color(q,N)]))
    # A witnessed failure of the stronger Heron condition is recorded. A Euclidean
    # three-site triangle on K must have Heron determinant three times a square.
    for y,z in combinations(range(1,N),2):
        a,b,c=[sq[color(k,N)] for k in (y,z,z-y)]
        D=2*(a*b+a*c+b*c)-a*a-b*b-c*c
        assert D>0
        if not is_square(D/3):
            coords=[0,y,z,str(a),str(b),str(c),str(D/3)];break
    if subset_check:
        # Dynamic edge-color masks for all 2^18 subsets. The quotient by ± and
        # the prescribed merge are applied to every new edge on insertion.
        masks=[0]*(1<<N)
        for subset in range(1,1<<N):
            v=(subset&-subset).bit_length()-1;rest=subset&(subset-1);e=masks[rest];ts=rest
            while ts:
                j=(ts&-ts).bit_length()-1;ts&=ts-1;e|=1<<color(j-v,N)
            masks[subset]=e
            if subset!=(1<<N)-1:assert e.bit_count()>=subset.bit_count()//2
    return {'N':N,'labels':len(sq),'witness_counts_by_directed_difference':hist,'exhaustive_proper_subsets':subset_check,
            'first_K_triangle_obstruction_at_0':[str(o) for o in coords]}
if __name__=='__main__':print(json.dumps([test(2*3**d,d==2) for d in range(2,6)],sort_keys=True))
