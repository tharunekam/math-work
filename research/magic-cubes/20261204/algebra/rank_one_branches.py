"""Count geometric free branch values from CM kernels, using integer arithmetic."""
from itertools import combinations,product
from collections import Counter

def multiply(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d

def norm(x):
    a,b=x
    return a*a-a*b+b*b

def subtract(x,y):
    return x[0]-y[0],x[1]-y[1]

def remainder(x,y):
    a,b=y
    u,v=multiply(x,(a-b,-b))
    d=norm(y)
    near=product((u//d,u//d+1),(v//d,v//d+1))
    r=min((subtract(x,multiply(q,y)) for q in near),key=norm)
    assert norm(r)<d
    return r

def ideal_gcd(x,y):
    while y != (0,0):
        x,y=y,remainder(x,y)
    return x

def kernels(k,n):
    return ((n-k,0),(n,-k),(n+k,k))

def free_zeros(k,ideals):
    """Cardinality upstairs of common kernels with [k]R nonflex."""
    h=ideals[0]
    for a in ideals[1:]:
        h=ideal_gcd(h,a)
    return norm(h)-norm(ideal_gcd(h,(k,-k)))

def branch_floor(k,n,m):
    N=kernels(k,n)
    M=kernels(k,m)
    zn=sum(free_zeros(k,[a]) for a in N)
    zm=sum(free_zeros(k,[b]) for b in M)
    hits=sum(free_zeros(k,[a,b]) for a,b in product(N,M))
    distinct=zn+zm-2*hits
    assert distinct%3==0
    return distinct//3

if __name__=='__main__':
    histogram=Counter()
    unresolved=[]
    for k in range(1,9):
        ns=[n for n in range(-8,9) if n not in (0,k) and max(map(norm,kernels(k,n)))<=64]
        pair={p:branch_floor(k,*p) for p in combinations(ns,2)}
        for triple in combinations(ns,3):
            bound=max(pair[p] for p in combinations(triple,2))
            histogram[bound]+=1
            if bound<3:
                unresolved.append((k,triple,bound))
        print('pivot',k,'columns',ns,'triples',len(list(combinations(ns,3))))
    print('all triples',sum(histogram.values()),'lower bounds',sorted(histogram.items()))
    print('unresolved',unresolved)
    assert not unresolved
