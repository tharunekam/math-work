from fractions import Fraction as Q
from math import isqrt
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import json


def sample_coefficient_checks():
    count=0
    for m in range(8,33):
        for R in range(m+1):
            for s in range(min(R,2)+1):
                a=Q(R*(m-R),m*(m-1)); af=Q((R-s)*(m-R),(m-s)*(m-s-1))
                assert a-af <= Q(2*s,m)
                count+=1
    return count


def cubic_identity_on_sidon():
    # Exact squared-polynomial identity for nontrivial signed linear coefficients.
    n=12; count=0; coeff=[(-1)**i*(i+1) for i in range(n)]
    for k in range(n+1):
        for A in combinations(range(n),k):
            differences=[j-i for i,j in combinations(A,2)]
            if len(differences)!=len(set(differences)):continue
            ell=sum(coeff[i] for i in A); P=differences.count(2)
            assert (1-P)*ell*ell == ((1-P)*ell)**2
            count+=1
    return count


def split_budget(j):
    t=2**(2*j);r=2**20*t;n=t*t*r*(2*r-1)//2;m=n//(2*t);p=Q(t*r,n)
    M=128*t*isqrt(r);rho=Q(1,64);mu=m*p
    upper_genuine=Q(21,10*r)*Q(101,100)*p+64*p*p
    upper=(upper_genuine+16384*p*p)/(t*p*p)
    assert upper < Q(9,4)
    assert 1-(n-2)*p*p*(1-Q(2,r)) <= Q(21,10*r)
    assert 5*mu/(rho*m*(m-1)) <= p*p
    theta=2*t-2-Q(t*t,2*M)
    S=Q(4096*M*t,n*n)*p*p
    ceil_root=isqrt(n)+(isqrt(n)**2<n)
    lower=(Q(512,330)*theta*p*p-12*n*S-22*n*ceil_root*S)/(t*p*p)
    assert lower > Q(11,4)
    return {'j':j,'pre_spatial_normalized_upper_lt':'9/4','spatial_normalized_lower_gt':'11/4','normalized_gap_gt':'1/2'}


if __name__ == '__main__':
    print(json.dumps({'forced_sampling_checks':sample_coefficient_checks(),'sidon_subsets_checked':cubic_identity_on_sidon(),'budgets':[split_budget(j) for j in [40,41,42,50]],'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
