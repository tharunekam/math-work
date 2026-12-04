"""Test divisibility (including translates by torsion) in the generic rank-three span."""
from itertools import product
from sympy import primerange
from math import prod
from moving_1416_genus import seed, multiply, addition


def rank(rows,p):
    A=[list(r) for r in rows];n=0
    for j in range(len(A[0])):
        k=next((l for l in range(n,len(A)) if A[l][j]%p),None)
        if k is None:continue
        A[k],A[n]=A[n],A[k]
        v=pow(A[n][j]%p,-1,p)
        A[n]=[(c*v)%p for c in A[n]]
        for k in range(len(A)):
            if k!=n:
                v=A[k][j]
                A[k]=[(a-v*b)%p for a,b in zip(A[k],A[n])]
        n+=1
    return n


def check(ell):
    rows=[];target=3+(ell==3)
    if ell==3:
        # Alpha rows at the two separately verified F43 evaluations.
        for t in [4,5]:
            P,Q1,Q2,K,D=seed(t,43)
            chars={pow(3,k*14,43):k for k in range(3)}
            q=[P,Q1,Q2,(0,4*D%43)]
            row=[chars[pow((S[1]+4*D)%43,14,43)] for S in q]
            rows.append(row)
            print('alpha',43,t,row)
    for p0 in primerange(5,1000):
        p=int(p0);n=p+1
        if p%3!=2 or n%ell or n%(ell*ell)==0:continue
        for t in range(2,p):
            data=seed(t,p)
            if not data:continue
            P,Q1,Q2,K,D=data;q=[P,Q1,Q2]
            if ell==3:q.append((0,4*D%p))
            im=[multiply(s,n//ell,p) for s in q]
            J=next((s for s in im if s is not None),None)
            if J is None:continue
            logs=[multiply(J,k,p) for k in range(ell)]
            row=[logs.index(s) for s in im]
            if rank(rows+[row],ell)>len(rows):
                rows.append(row);print('ell',ell,'p',p,'u',t,'J',J,'logs',row)
                if len(rows)==target:return rows
    kills=[]
    for v in product(range(ell),repeat=target):
        if any(v) and all(sum(a*b for a,b in zip(v,r))%ell==0 for r in rows):kills.append(v)
    print('remaining nonzero directions',kills)
    return rows

if __name__=='__main__':
    for ell in (2,3,5,17):
        rows=check(ell)
        print('prime',ell,'rank of certificates',len(rows))
