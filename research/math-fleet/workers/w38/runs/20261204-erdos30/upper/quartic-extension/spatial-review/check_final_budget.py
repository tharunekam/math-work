from fractions import Fraction as Q
from math import isqrt
from hashlib import sha256
from pathlib import Path
import json


def check(j):
    t = 2**(2*j)
    r = 2**20*t
    n = t*t*r*(2*r-1)//2
    p = Q(t*r, n)
    M = 128*t*isqrt(r)
    assert isqrt(r)**2 == r and 8*M < n//2
    eta2 = Q(16*M, n)
    e2 = Q(64,M) + 16*eta2 + Q(32,r*r)
    assert Q(3,r)+eta2+e2+Q(1,512) < Q(1,256)
    young_cost = Q(9216,r*r)+4096*e2
    assert young_cost == Q(262144,M)+Q(1048576*M,n)+Q(140288,r*r)
    outside_frequency_cost = Q(t*t, 2*M*M)
    assert r*outside_frequency_cost == Q(1,32768)
    scaled = Q(1,32)-r*(8*p+young_cost+outside_frequency_cost+Q(40960*M*t,n))
    assert scaled > Q(1,64)
    spatial_entry_loss_over_p4 = Q(8192*M*t,n*n)/(p*p)
    assert spatial_entry_loss_over_p4 < Q(1,1024)
    lower_bounds = [p**4/1024, p**3/16-8*p**4, p**2/2-6*p**3, p-6*p**2-8*p**4, 1-4*p-12*p**3]
    assert min(lower_bounds) > 0
    return {'j':j,'scaled_schur_lower':str(scaled),'atom_perturbation_over_p4_lt':'1/1024','all_possible_nonstructural_atom_lower_bounds_positive':True}


if __name__ == '__main__':
    print(json.dumps({'parameters':[check(j) for j in [40,41,42,50]],'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
