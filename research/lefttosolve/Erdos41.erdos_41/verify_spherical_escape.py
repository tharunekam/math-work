"""Exact radius moments for the positive angular-cone sharpness construction."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def radius_masses(d, upper):
    m1, m2, m3 = d, d*(d+1), d*(d+1)*(d+2)
    b = F(upper*m2-m3, upper*m1-m2)
    pu = (m2-b*m1)/(upper*(upper-b))
    pb = (upper*m1-m2)/(b*(upper-b))
    return [(F(0),1-pu-pb), (b,pb), (F(upper),pu)]


def check(d, upper):
    rows = radius_masses(d, upper)
    assert min(p for _, p in rows) >= 0
    assert sum(p for _, p in rows)==1
    observed = [sum(p*x**k for x,p in rows) for k in range(1,4)]
    assert observed == [d,d*(d+1),d*(d+1)*(d+2)]
    deficit = 1-F(d*(d+1)**2,observed[2])
    assert deficit == F(1,d+2)
    assert (d-2)*deficit+2*deficit == F(d,d+2)


def main():
    dims = [2,3,4,8,16,63,256,1000]
    cases = 0
    for d, multiplier in product(dims,[4,8,17,521,10007]):
        check(d, multiplier*(d+2))
        cases += 1
    print(json.dumps({"dimensions":dims,"rational_cubatures":cases,
        "largest_link_norm":str(F(max(dims),max(dims)+2)),
        "sha256":sha256(Path(__file__).read_bytes()).hexdigest()},sort_keys=True))


if __name__=="__main__":
    main()

