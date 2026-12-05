"""Exact, optimizer-independent replay for the Andrasfai-8 core of Vega16.

Use deci-units of mass. At simplex vertex k each core capacity is 0 or 2.
Index i denotes the four consecutive cyclic vertices i through i+3. Within
a heavy block, fill its first or last triple and put the rest on its endpoint.
"""
from itertools import combinations_with_replacement, product
import json

N=8
E=[[int(i==j) for j in range(N)] for i in range(N)]
T=[1]*N
P=[[0 if k in (i,(i+3)%N,(i+6)%N) else 2 for k in range(N)] for i in range(N)]
PAIRS=list(combinations_with_replacement(range(N),2))


def product_coeff(a,b):
    return [a[i]*b[j]+(i!=j)*a[j]*b[i] for i,j in PAIRS]


def certificate(bits):
    heavy=[i+4*b for i,b in enumerate(bits)]
    margins=[]
    for i in heavy:
        for rev in (False,True):
            sat =(i+1)%N if rev else i
            end =(i+3)%N if rev else i
            rest=[t+2*e for t,e in zip(T,E[sat])]
            assert all(5*t-sum(P[(sat+j)%N][k] for j in range(3))==rest[k] for k,t in enumerate(T))
            cost=product_coeff(P[end],rest)
            margins.append([4*t-2*c for t,c in zip(product_coeff(T,T),cost)])
    for length in (1,2,3,4,5,6):
        for idx in combinations_with_replacement(range(8),length):
            remainder=[sum(margins[i][j] for i in idx) for j in range(len(PAIRS))]
            if min(remainder)<0:continue
            assert sum(remainder)==56*length
            return {'heavy':heavy,'selectors':[[heavy[i//2],bool(i%2)] for i in idx],
                    'coefficients':remainder}
    raise ValueError(f'no certificate for {bits}')


def check_cyclic_identity():
    def plus(a,b):
        return [x+y for x,y in zip(a,b)]
    for i in range(N):
        j = (i+3)%N
        k = (i+5)%N
        h = (i+6)%N
        p = product_coeff(P[i],plus(T,[2*x for x in E[i]]))
        r = product_coeff(P[k],plus(T,[2*x for x in E[j]]))
        gap = [8*z-2*x-2*y for z,x,y in zip(product_coeff(T,T),p,r)]
        positive = [8*x+4*y+8*z+8*t for x,y,z,t in zip(
            product_coeff(plus(E[i],E[j]),plus(E[i],E[j])),
            product_coeff(plus(E[k],E[h]),T),
            product_coeff(E[i],E[h]),product_coeff(E[j],E[k]))]
        assert gap==positive

def all_cells():
    check_cyclic_identity()
    return {''.join(map(str,b)):certificate(b) for b in product(range(2),repeat=4)}


if __name__=='__main__':print(json.dumps(all_cells(),indent=2))
