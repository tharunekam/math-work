"""Exact incidence spectra for a signed ternary cap with one negative point."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
import json


def projective_hyperplanes(dimension):
    return (3**dimension-1)//2


def matrix_inverse(matrix):
    n=len(matrix)
    a=[[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        p=next(i for i in range(j,n) if a[i][j])
        a[j],a[p]=a[p],a[j]
        den=a[j][j];a[j]=[x/den for x in a[j]]
        for i in range(n):
            if i==j:continue
            mul=a[i][j]
            a[i]=[x-mul*y for x,y in zip(a[i],a[j])]
    return [row[n:] for row in a]


@cache
def coefficients(sizes):
    r=min(4,len(sizes))
    mat=[[comb(k,j) for k in sizes[:r]] for j in range(r)]
    return matrix_inverse(mat)


def distributions(sizes,moments):
    r=min(4,len(sizes))
    inv=coefficients(sizes)
    # At most one free bin remains, bounded by its contribution to each moment.
    last=range(min((moments[j]//comb(sizes[-1],j) for j in range(4) if comb(sizes[-1],j)),default=0)+1) if len(sizes)>r else [0]
    for count in last:
        rhs=[v-count*comb(sizes[-1],j) for j,v in enumerate(moments)]
        h=[sum(a*b for a,b in zip(row,rhs[:r])) for row in inv]
        if any(x.denominator!=1 or x<0 for x in h):continue
        h=list(map(int,h))+([count] if len(sizes)>r else [])
        if all(sum(comb(k,j)*v for k,v in zip(sizes,h))==m for j,m in enumerate(moments)):
            yield h


@cache
def krawtchouk(n,t,k):
    return sum((-1)**i*2**(t-i)*comb(k,i)*comb(n-k,t-i)
               for i in range(t+1) if i<=k and t-i<=n-k)


def dual_pass(n,d,a,b,sizes_a,sizes_b):
    # The signed evaluation code lies in the ordinary orthogonal dual after
    # negating the special coordinate. This operation preserves split weights.
    A={(0,0):1}
    A.update({(n-k,1):2*c for k,c in zip(sizes_a,a)})
    A.update({(n-k,0):2*c for k,c in zip(sizes_b,b)})
    assert sum(A.values())==3**d
    for i,j in product(range(n+1),range(2)):
        raw=sum(krawtchouk(n,i,u)*krawtchouk(1,j,v)*c for (u,v),c in A.items())
        if raw % 3**d:return False
        q=raw//3**d
        if q<A.get((i,j),0) or (i+j>0 and q%2):return False
        if 0<i+j<4 and q:return False
    return True


def investigate(n,d):
    sizes_a=tuple(k for k in range(0,n+1,3) if n-k+1>=4)
    sizes_b=tuple(k for k in range(1,n+1,3) if n-k>=4)
    rows=[]
    for t in range(comb(n,2)//3+1):
        a0=[3**(d-1),n*3**(d-2),comb(n,2)*3**(d-3),(comb(n,3)-t)*3**(d-4)]
        b0=[projective_hyperplanes(d-1),n*projective_hyperplanes(d-2),
            comb(n,2)*projective_hyperplanes(d-3),comb(n,3)*projective_hyperplanes(d-4)+t*3**(d-4)]
        for b in distributions(sizes_b,b0):
            for a in distributions(sizes_a,a0):
                if dual_pass(n,d,a,b,sizes_a,sizes_b):
                    rows.append(dict(projected_collinear_triples=t,missing_negative=a,through_negative=b))
    return dict(positive_marks=n,signed_span_dimension=d,missing_sizes=sizes_a,through_sizes=sizes_b,profiles=rows)


if __name__=='__main__':
    result=[investigate(n,d) for n in (13,16) for d in (5,6,7)]
    assert [len(z['profiles']) for z in result]==[0,1,1,0,24,36]
    print(json.dumps(result,indent=2))
