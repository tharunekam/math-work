"""Integer residue-occupancy identities and a projected-hull row for the finite relaxation."""
from functools import lru_cache
import json


def class_values(n):
    a,b,c=n
    return (a*a+2*b*c,c*c+2*a*b,b*b+2*a*c), a*a+b*b+c*c


def score(n, a, b, g):
    sums,d0=class_values(n)
    return sum(x*y for x,y in zip(a,n)) + sum(x*y for x,y in zip(b,sums)) + g*d0


@lru_cache(maxsize=None)
def maximum(k,a,b,g):
    if k<0 or len(a)!=3 or len(b)!=3 or not all(type(x) is int for x in (*a,*b,k,g)):
        raise ValueError("integer coefficients and a nonnegative integer size required")
    return max(score((u,v,k-u-v),a,b,g) for u in range(k+1) for v in range(k-u+1))


def projected_row(model,a,b,g):
    """Return (terms,rhs) for the finite integer model in exact.py, with no extra columns."""
    k=model.k;limit=maximum(k,tuple(a),tuple(b),g)
    terms=[(i,a[i%3]) for i in range(len(model.sites)//2+1)]
    terms.extend((j,b[s%3]*r) for s,site in enumerate(model.sites) for j,r in site)
    terms.extend((model.d[h],2*g) for h in range(3,len(model.d),3))
    return terms,limit-g*k


def test():
    N=11
    masks=1<<(N+1)
    signs=[((2,-3,5),(4,-2,-1),2),((-1,0,1),(1,0,-1),-4),
           ((0,0,0),(-1,2,0),2),((1,4,2),(5,-2,3),-3)]
    tangent_count=0
    for mask in range(masks):
        A=[j for j in range(N+1) if mask>>j&1]; k=len(A)
        n=tuple(sum(x%3==j for x in A) for j in range(3))
        sums=tuple(sum((x+y)%3==j for x in A for y in A) for j in range(3))
        d0=k+2*sum((x-y)%3==0 for x in A for y in A if y<x)
        assert (sums,d0)==class_values(n)
        assert 2*sum(t*t for t in sums)==2*d0*d0+(k*k-d0)**2
        for j in range(3):
            s=sums[2*j%3]
            assert 3*(s+d0)-2*k*k==(3*n[j]-k)**2
            for q in range(-1,k+1):
                assert (3*(2*q+1)-2*k)*n[j]-s-d0 <= 3*q*(q+1)-k*k
                tangent_count+=1
        for a,b,g in signs:
            assert score(n,a,b,g)<=maximum(k,a,b,g)
    return {'subsets':masks,'tangent_inequalities':tangent_count,
            'support_function_inequalities':len(signs)*masks,
            'class_triples_for_k52':sum(1 for i in range(53) for j in range(53-i))}


if __name__=='__main__':
    print(json.dumps(test(),indent=2))
