"""Check the finite scalar estimates and small exact permanent diagnostics."""
from fractions import Fraction as F
from itertools import permutations
from math import prod, isqrt
import json


def audit():
    n, R = 10**100, 10000
    rho = F(31,32)
    assert F(63,64)**64 < F(1,2) and rho**32 < F(1,2)
    assert 18*n**3 < 2**1100 and isqrt(n)//128-1 >= 1100
    assert F(1,4*n)*(n//2-8)/(1+F(20,n)) >= F(1,16)
    assert F(1,16)*(1-F(2000,n))**2*(1-F(20,n)) > F(1,32)
    q=F(3*isqrt(n),n)
    assert (1-F(1,32)+q)/(1-q) <= F(63,64) and q< F(1,2)
    assert F(25000*(R+1)*(R+2),n)<F(1,2)
    r=R+1
    lo=F(1,1+F(50000*r*(r+1),n))
    hi=(1+F(50000*r*(r+1),n))/(1-F(3*r*(r-1),2*n))
    assert 1-lo <= F(100000*(r+1)**2,n) and hi-1 <= F(100000*(r+1)**2,n)
    err=F(10**6*(R+2)**4,n)+F(260000*(R+1)**2,2**((R-1)//32))
    assert err < F(1,10**70)
    powers=960*(2/(1-rho)+rho/(1-rho)**2)
    assert powers < 2*10**6
    gap_error=F(2*10**8+50,n)+F(3,10**70)+F(2*10**6,isqrt(n))
    assert gap_error < F(1,1000) < F(1,15)
    assert 2*F(2,3)**3/(1-F(2,3)**2)-1==F(1,15)
    return {"order": str(n), "R":R, "checked_error_below":"1/1000","analytic_margin":"1/15"}


def bands(n):
    m=n//2
    return [0,2,n-1,1]+[(j//2+1 if j%2==0 else n-(j+1)//2+1) for j in range(4,n)]


def perm(f):
    n=len(f)
    vals=[0]*(1<<n);vals[0]=1
    for mask in range(1,1<<n):
        i=mask.bit_count()-1
        t=mask
        while t:
            bit=t&-t
            vals[mask]+=f[abs(i-(bit.bit_length()-1))]*vals[mask^bit]
            t-=bit
    return vals[-1]


def exact_cases():
    result={}
    for n in (6,8,10,12,14,16):
        f=bands(n)
        assert sorted(f)==list(range(n))
        direct=perm(f)
        if n==6:
            assert direct==sum(prod(f[abs(i-j)] for i,j in enumerate(s)) for s in permutations(range(n)))
        f[2],f[3]=f[3],f[2]
        switched=perm(f)
        result[n]=[str(direct),str(switched)]
    return result


print(json.dumps({"finite_certificate":audit(),"small_exact_before_after":exact_cases()},sort_keys=True))
