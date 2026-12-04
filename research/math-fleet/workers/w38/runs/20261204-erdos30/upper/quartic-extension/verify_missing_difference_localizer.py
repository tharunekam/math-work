"""Exact parameter bounds in the missing-difference localizer witness."""
from fractions import Fraction as Q
from math import isqrt
import json

def verify(exponent):
    K=2**20; t=2**exponent; r=K*t; rho=Q(1,64)
    B=t*r*(2*r-1)//2; m=B//2; n=t*B; N=n//2; p=Q(r,B)
    M=128*t*isqrt(r)
    assert isqrt(r)**2 == r
    # Wave autocorrelation (pi < 4) and H-projection correction bounds.
    angle=Q(16*M,N)
    assert angle**2/2 < Q(1,100)
    assert Q(99,100)*n/8 - 2 - 2*(isqrt(n)+1) >= Q(n,10)
    assert Q(n,32)-3 >= Q(n,33)
    # Block-averaging trace remaining inside the nonconstant band.
    theta_sum=2*t-2-Q(t*t,2*M)
    assert theta_sum >= Q(15*t,8)
    # Upper bound on original missing probability and uncorrected conditional loss.
    R=Q(n-2)*p*p
    missing=1-R*(1-Q(2,r))
    assert 0<=missing<=Q(21,10*r)
    assert Q(1,m-1) <= Q(1,100)
    assert Q(5,1)*Q(r,2)/(rho*m*(m-1)) < p*p
    # Expanded receiving error budgets, using sqrt(n)>=t(r-1).
    S=4096*p*p*M*t/(n*n)
    spatial_loss=12*n*S+22*n*S*(isqrt(n)+1)
    rank=Q(512,330)*theta_sum*p*p
    assert rank-spatial_loss > Q(11,4)*t*p*p
    baseline=Q(21,10*r)*Q(101,100)*p+64*p*p
    prior_edits=16384*p*p
    assert baseline+prior_edits < Q(9,4)*t*p*p
    return dict(t_exponent=exponent, scaled_original_and_edits_upper=str((baseline+prior_edits)/(t*p*p)),
                scaled_spatial_lower=str((rank-spatial_loss)/(t*p*p)), verdict="missing-difference affine-square < -t*p^2/2")

print(json.dumps({"scope":"Exact scalar verification for the chosen missing-difference localizer. The general proof supplies the moment bounds.","parameters":[verify(e) for e in (80,82,100)]},indent=2))
