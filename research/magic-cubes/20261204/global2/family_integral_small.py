"""Exact remaining specialization check when the uniform Gram bound is below threshold."""
from math import gcd,isqrt
from low_index_seeds import rows,height
from missing_corner import minimum_degree_certificates,signed_multiples,add
from sympy import integer_nthroot

def small(bound):
    for k,n,m in [(-8,1,2),(9,1,-3)]:
        count=0
        tested=0
        maxnorm=0
        for a in range(2,bound+1):
            for b in range(1,a):
                if gcd(a,b)!=1:continue
                grid=rows(a,b,k,n,m)
                if not grid:continue
                count+=1
                r=grid[0][1]
                for i in [1,2]:
                    D,P,Q,cap,norm=minimum_degree_certificates(grid,i,False)
                    maxnorm=max(maxnorm,norm)
                    radius=isqrt(norm)
                    ps=signed_multiples(P,radius)
                    qs=signed_multiples(Q,radius)
                    for h in range(-radius,radius+1):
                        for j in range(-radius,radius+1):
                            if not 0<h*h+j*j<=norm:continue
                            T=add(ps[h],qs[j]);tested+=1
                            if T is None or T[0]==0:continue
                            x=(T[1]-36*D)/(6*T[0])
                            if x<=1 or x==r or height(x)>height(r):continue
                            C=x**3+grid[3-i][0]**3-1
                            ok=integer_nthroot(C.numerator,3)[1] and integer_nthroot(C.denominator,3)[1]
                            print('SINGLE AXIS CANDIDATE',a,b,k,i,h,j,'other cube?',ok,flush=True)
                            assert not ok
        print("index",k,"height bound",bound,"eligible six-root specializations",count,"candidate lattice pairs evaluated",tested,"largest squared index threshold",maxnorm,flush=True)

if __name__=="__main__":
    small(30)
