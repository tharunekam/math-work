from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


def polarized_covariance():
    # Exact independent contraction of the diagonal and polarized off-diagonal frame.
    for d in range(2,10):
        theta = [Q(k*k,3*d) for k in range(d)]
        c = [Q((-1)**k*(k+2),d+1) for k in range(d)]
        direct = sum(theta[i]*c[i]**2 for i in range(d))
        for a in range(d):
            for b in range(a+1,d):
                direct += (theta[a]+theta[b])*((c[a]+c[b])**2+(c[a]-c[b])**2)/2
        closed = sum((sum(theta)+(d-1)*theta[a])*c[a]**2 for a in range(d))
        assert direct == closed


def verify(j):
    t=2**(2*j);K=2**20;r=K*t;n=t*t*r*(2*r-1)//2;M=128*t*isqrt(r)
    h=8*M//t; p=Q(t*r,n)
    assert h==1024*isqrt(r) and Q(h,t)<=Q(1,2**20)
    upper=Q(2121,1000)+Q(4099*h+9,t)
    assert upper < Q(9,4)
    root=isqrt(n)+(isqrt(n)**2<n)
    S=Q(4096*M*t,n*n)*p*p
    lower=3-(10*n+22*n*root)*S/(t*p*p)
    assert lower>Q(11,4) and lower-upper>Q(1,2)
    assert Q(90112*256,isqrt(r))+Q(40960*256,isqrt(r)) < Q(1,4)
    return {'j':j,'negative_subspace_dimension':str(h),'surplus_margin_normalized_gt':'1/2'}


if __name__ == '__main__':
    polarized_covariance()
    print(json.dumps({'exact_frame_dimensions_checked':list(range(2,10)),'parameter_checks':[verify(j) for j in [40,41,42,50]],'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}, indent=2))
