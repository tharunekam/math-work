"""Recompute the two different sharp support thresholds on each parity."""
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))
def shifts(H,e):
    f=[0,1]
    while f[-1] <= H:
        f.append(f[-1]+f[-2])
    return sorted({a+b*b for a in f[2:] for b in f[2:]
                   if a+b*b<=H and (a+b*b)%2!=e and (a%2 or b%2)})
def pool(X):
    # A prime dividing no nonzero difference can hit at most one shift.
    potential=set()
    for a,b in combinations(X,2):
        d=b-a
        while d%2==0: d//=2
        q=3
        while q*q<=d:
            if d%q==0:
                potential.add(q)
                while d%q==0: d//=q
            q+=2
        if d>1: potential.add(d)
    potential.update(q for q in range(3,len(X)+1,2) if prime(q))
    rows=[]
    for p in sorted(potential):
        m={}
        for j,a in enumerate(X):
            m[a%p]=m.get(a%p,0)|(1<<j)
        rows.append((p,tuple(m.items())))
    return rows

def possible(k,X,ordered):
    rows=pool(X)
    full=(1<<len(X))-1
    nodes=0
    def rec(mask,left,rest):
        nonlocal nodes
        nodes+=1
        n=mask.bit_count()
        if n<=left: return True
        if left==0: return False
        data=[]
        for p,groups in rest:
            hits=[(r,v&mask) for r,v in groups if v&mask]
            cap=max((v.bit_count() for _,v in hits),default=0)
            if cap>1 or (ordered and len(hits)==p):
                data.append((p,hits,cap))
        caps=sorted((c-1 for _,_,c in data if c>1),reverse=True)
        if n>left+sum(caps[:left]): return False
        if not ordered:
            data.sort(key=lambda row:(-row[2],row[0]))
        p,masks,cap=data[0]
        rest=[(q,h) for q,h,_ in data[1:]]
        forced=ordered and len(masks)==p
        for r,m in sorted(masks,key=lambda item:-item[1].bit_count()):
            if (m.bit_count()>=2 or forced) and rec(mask^m,left-1,rest):
                return True
        return (not forced) and rec(mask,left,rest)
    return rec(full,k,rows),nodes

def main():
    data=json.loads((Path(__file__).parent/'sharp-heights.json').read_text())
    for row in data:
        e,k=row['input_parity'],row['k']
        H=row['transversal_height']
        X=shifts(H,e)
        result,nodes=possible(k,X,False)
        assert not result and nodes>0 and len(X)==row['shift_count_at_transversal']
        small=row['minimum_prime_shift_progression']
        M,r,a=map(int,(small['modulus'],small['prime_residue'],small['CRT_residue']))
        C=small['columns']
        assert len(C)<=k and len({p for p,_ in C})==len(C)
        assert M%2==0 and (r+H)%M==a and a%2==e and gcd(M,r)==1
        for p,v in C:
            assert prime(p) and M%p==0 and a%p==v
        assert all(any(x%p==v for p,v in C) for x in X if x<H)
        assert X[-1]==H
        L=row['least_factor_height']
        if L!=H:
            assert L<H and not possible(k,shifts(L,e),True)[0]
        sample=row['least_factor_example']
        n=int(sample['n'])
        labels=sample['shift_to_least']
        assert n>=L+3 and n%2==e
        assert [x for x,q in labels]==shifts(L-1,e)
        for x,q in labels:
            assert prime(q) and (n-x)%q==0 and all((n-x)%d for d in range(2,q))
        assert len({q for x,q in labels})==k
        anchor=row['least_factor_anchor']
        A,P=int(anchor['a']),int(anchor['m'])
        assert anchor['compatible'] and A%2==e and gcd(A-L,P)==1
        for x,q in labels:
            assert P%q==0 and (A-x)%q==0
            assert all(P%d==0 and (A-x)%d for d in range(2,q) if prime(d))
        print(e,k,H,L,len(X),nodes)
    print("All 24 unrestricted threshold certificates, exact least-factor thresholds and infinitely repeating CRT fixtures passed.")

if __name__=='__main__':
    main()
