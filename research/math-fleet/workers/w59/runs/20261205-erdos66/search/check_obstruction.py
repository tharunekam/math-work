"""Verify an 11-row arithmetic obstruction for one specific finite Erdős 66 prefix."""
import argparse
import hashlib
import json
import math
from pathlib import Path

EXPECTED_SHA256 = "7dca193bbb0cf347e96cbbca3838a5e7f2c0510aa41362af8528b003937641f4"
# Positive weights use each upper bound, negative weights each lower bound.
WEIGHTS = {3:-1, 4:-1, 9:2, 16:-3, 26:3, 28:2, 31:-1, 32:-1, 34:1, 36:1, 40:-1}


def check(path):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != EXPECTED_SHA256:
        raise ValueError("The obstruction refers to the original 512 certificate bytes")
    cert = json.loads(data)
    H = cert['horizon']
    A = set(cert['elements'])
    coeff = [0] * (1 + max(WEIGHTS))
    rhs = 0
    raw_rhs = 0
    for s, weight in WEIGHTS.items():
        n = H+s
        level = (n+1).bit_length()-1
        radius = 2 * (1 + math.isqrt(level-1))
        old = sum(n-i in A for i in A)
        lower = (2*level-radius-old+1)//2
        upper = (2*level+radius-old)//2
        rhs += weight * (upper if weight > 0 else lower)
        raw_rhs += weight * (2*level + (radius if weight > 0 else -radius) - old)
        for i in A:
            if i <= s:
                coeff[s-i] += weight
    # A bit with a negative coefficient can lower the total by at most its coefficient.
    least = sum(v for v in coeff if v < 0)
    if least <= rhs:
        raise ValueError(f"No contradiction: minimum {least}, upper bound {rhs}")
    print(f"{len(WEIGHTS)} rows imply sum(w_j*x_j) <= {rhs}; the minimum is {least}.")
    if 2*least <= raw_rhs:
        raise ValueError("Raw real-relaxation contradiction failed")
    print(f"Even before integer rounding, twice that sum is <= {raw_rhs}; its minimum is {2*least}.")
    print(f"Fixed prefix [0,{H}) cannot satisfy all constraints through n={H+max(WEIGHTS)}.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    check(parser.parse_args().certificate)
