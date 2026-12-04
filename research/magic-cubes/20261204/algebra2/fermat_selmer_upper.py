"""Explicit unconditional Elkies--Rogers 3-isogeny rank upper bounds for 3∤k."""
from itertools import product
from sympy import factorint
from math import prod

def rank3(rows):
    A=[list(v) for v in rows]
    h=0
    for col in range(len(A[0])):
        p=next((p for p in range(h,len(A)) if A[p][col]%3),None)
        if p is None:continue
        A[p],A[h]=A[h],A[p]
        inv=pow(A[h][col],-1,3)
        A[h]=[x*inv%3 for x in A[h]]
        for j in range(len(A)):
            if j!=h:
                s=A[j][col]
                A[j]=[(a-s*b)%3 for a,b in zip(A[j],A[h])]
        h+=1
    return h

def prove(k):
    assert k>1 and k%3
    factors=sorted(factorint(k).items());assert all(e in (1,2) for p,e in factors)
    bases=[p**e for p,e in factors]
    labels=[];rows=[]
    for i,(q,e) in enumerate(factors):
        if q%3!=1:continue
        eta=next(pow(a,(q-1)//3,q) for a in range(2,q) if pow(a,(q-1)//3,q)!=1)
        dictionary={1:0,eta:1,eta**2%q:2}
        vals=[0 if j==i else dictionary[pow(a,(q-1)//3,q)] for j,a in enumerate(bases)]
        vals[i]=(-sum(vals))%3
        labels.append(q);rows.append(vals)
    if k%9 in (1,8):
        chi={pow(2,j,9):j%3 for j in range(6)}
        labels.append(9);rows.append([chi[a%9] for a in bases])
    rank=rank3(rows) if rows else 0
    cap=len(rows)+len(bases)-2*rank-1
    print("k",k,"prime powers",bases,"row labels",labels,"matrix",rows,"rank mod 3",rank,"algebraic rank upper bound",cap)
    return cap

if __name__=='__main__':
    assert prove(4222483867)==6
    print("index-16 rank-one control")
    assert prove(300030001)==1
