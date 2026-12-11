from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
@lru_cache(None)
def nonclique(n):
    M=n*(n-1); k=2*(n-3); best=Q(0)
    for T in range(n,n*n+1):
        P=Q(T*T,n)-T
        S=Q(T*T,n)+P*P/M
        if P>M:
            S=Q(T*T,n)+k+(P-k)**2/(M-k)
        R=(n-1)*(n*S-T*T)
        scale=10**6
        root=isqrt((R.numerator*scale**2)//R.denominator)
        L=(T+Q(root,scale))/n
        bound=L*((T-L)/(n-1))**(n-1)
        best=max(best,bound)
    return best

def gram(n): return Q((n+1)**(n+1),4**n)
def ranks(p,N=40):
    B=[0]
    for n in range(1,N+1):
        H=1 if n<=4 else 2 if n<=7 else 4 if n<=10 else 16 if n<=12 else None
        v=max(0,n-sum(p**i<=H for i in range(1,10))) if H is not None else 0
        if 3<=n<=30:v=max(v,1+B[n-3])
        if 5<=n<=23:v=max(v,min(1+B[n-1],2+B[n-5]))
        B.append(max(v,B[-1]))
    return B
B2,B3=ranks(2),ranks(3)
def cuts(r):
    out=[]; baseline=0
    for u in range(r+1):
        for v in range(r+1):
            w=u+v-r
            if w<2:continue
            for a in range(w.bit_length(),w+1):
                for z in range(2,w+1):
                    if a+z>=w:continue
                    D=2**(2*(w-a))*3**(2*(w-z))
                    if D>gram(w):continue
                    for b in range(max(8,a,B2[u]),u-z):
                        for c in range(max(10,z,B3[v]),min(v-a-1,r-b-1)+1):
                            if u-b>w-a or v-c>w-z:continue
                            baseline+=1
                            # Clique star: at most b or c active rows in shared middle;
                            # all remaining rows have support one. Top: at most 3 per row.
                            star=gram(min(w,max(b,c)))
                            top=3**w
                            if w>=4 and D>max(nonclique(w),star,top):continue
                            out.append((u,v,w,a,z,b,c))
    return baseline,out
for r in range(27):
    assert cuts(r)==(0,[]), (r,cuts(r))
assert cuts(27)==(1,[])
assert cuts(28)==(9,[(27,21,20,7,12,14,13),(28,19,19,5,13,14,13),(28,20,20,6,13,14,13),(28,21,21,7,13,14,13)])
print("PASS: exact cut obstruction excluded through rank 27")
print("Rank 28 necessary tuples:",cuts(28)[1])
print("Order-19 nonclique bound <",int(nonclique(19))+1)
