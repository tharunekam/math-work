#!/usr/bin/env python3
"""Exact integer audit of characteristic-seven cap obstruction; no solver."""
from math import comb, isqrt
from collections import Counter

def triples(q):
    out = set()
    for d in range(-isqrt(4*(q+1)//7), isqrt(4*(q+1)//7)+1):
        z = 4*(q+1)-7*d*d
        t = isqrt(z)
        if t*t != z:
            continue
        for e in {t,-t}:
            if (q-1+3*e)%7:
                continue
            A = (q-1+3*e)//7
            if (q-1-A)%3:
                continue
            S = (q-1-A)//3
            if (S+d)%2:
                continue
            B,C = (S+d)//2,(S-d)//2
            if min(A,B,C)>=0:
                assert A+3*B+3*C==q-1
                assert (2*A-B-C)**2+7*(B-C)**2==4*(q+1)
                out.add((A,B,C))
    return out

# Independent direct search over A and B; C is determined by the mass.
def direct(q):
    return {(A,B,C) for A in range(q) for B in range((q-1-A)//3+1)
            if (q-1-A)%3==0
            for C in [(q-1-A)//3-B]
            if (2*A-B-C)**2+7*(B-C)**2==4*(q+1)}

def P(h):
    return (h-11)*(h-13)*(h-20)

def main():
    q=343
    T=triples(q)
    assert T==direct(q)
    assert T=={(48,42,56),(48,56,42),(39,45,56),(39,56,45),
               (60,42,52),(60,52,42),(33,51,52),(33,52,51)}
    H={A//3 for A,B,C in T if A%3==0}|{16}
    assert H=={11,13,16,20}
    assert all(P(h)<=0 for h in H)
    assert 9*8>7**2-1
    M=[comb(114,j)*(7**(6-j)-1)//6 for j in range(4)]
    assert M==[19608,319314,2576400,13706448]
    assert all(P(h)==6*comb(h,3)-82*comb(h,2)+580*h-2860 for h in range(21))
    total=6*M[3]-82*M[2]+580*M[1]-2860*M[0]
    assert total==97128>0
    # F_8 positive control: D={(log a,log(1+a)):a != 0,1}.
    powers=[1]
    for i in range(6):
        x=powers[-1]<<1
        powers.append(x^11 if x&8 else x)
    assert set(powers)==set(range(1,8))
    log={x:i for i,x in enumerate(powers)}
    D={(log[x],log[1^x]) for x in range(2,8)}
    assert {(2*x%7,2*y%7) for x,y in D}==D
    dif=Counter(((x-u)%7,(y-v)%7) for x,y in D for u,v in D if (x,y)!=(u,v))
    assert dif==Counter({(x,y):1 for x in range(1,7) for y in range(1,7) if x!=y})
    for a in range(7):
        for b in range(7):
            if not (a or b):
                continue
            N=Counter((a*x+b*y)%7 for x,y in D)
            if a*b*(a+b)%7:
                A,B,C=N[0],N[1],N[3]
                assert (A,B,C) in triples(7)
            else:
                assert N[0]==0
    print("q=343 triples:",sorted(T))
    print("hyperplane sizes:",sorted(H),"moments:",M,"contradiction:",total)
    print("q=7 positive control:",sorted(D),"30 ordered differences; 48 functionals checked")

if __name__=="__main__":
    main()
