"""Reproducible single-process two-stage Suyama ECM on the four residual wings."""
import argparse
import hashlib
import importlib
import json
import math
import platform
import sys
import time
from pathlib import Path

import sympy
from sympy.external.gmpy import GROUND_TYPES, MPZ

ecm = importlib.import_module('sympy.ntheory.ecm')
gcd_orig = ecm.gcd


def curve(n, b1, b2, sigma):
    calls = []
    def record(a, b):
        g = gcd_orig(a, b)
        calls.append(int(g))
        return g
    ecm.gcd = record
    t0 = time.perf_counter()
    try:
        value = ecm._ecm_one_factor(MPZ(n), B1=b1, B2=b2, max_curve=1, seed=[sigma])
    finally:
        ecm.gcd = gcd_orig
    if value is not None:
        value = int(value)
        assert 1 < value < n and n % value == 0
    return dict(sigma=sigma, B1=b1, B2=b2, gcd_calls=calls, factor=value, seconds=round(time.perf_counter()-t0,3))


def wings():
    for p in [2657, 3761]:
        wings = [2**p + sign*2**((p+1)//2)+1 for sign in (-1,1)]
        assert wings[0]*wings[1] == 4**p+1 and math.gcd(*wings)==1
        assert sum(w%5 == 0 for w in wings) == 1
        for sign, w in zip(('-', '+'), wings):
            c = 5 if w%5 == 0 else 1
            n = w//c
            assert n%5!=0
            yield p, sign, c, n


def main():
    parser=argparse.ArgumentParser(__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('B1',type=int)
    parser.add_argument('B2',type=int)
    parser.add_argument('sigma',nargs='+',type=int)
    a=parser.parse_args()
    assert 0 < a.B1 < a.B2 and a.B1%2==a.B2%2==0
    with a.out.open('x') as f:
        def emit(d):
            print(json.dumps(d), file=f, flush=True)
        emit(dict(implementation='sympy.ntheory.ecm._ecm_one_factor', sympy=sympy.__version__, ground=GROUND_TYPES,
                  python=platform.python_version(), source_sha256=hashlib.sha256(Path(ecm.__file__).read_bytes()).hexdigest()))
        for s in a.sigma:
            for p,sign,c,n in wings():
                row=curve(n,a.B1,a.B2,s)
                emit(dict(p=p,sign=sign,divide=c,n_bits=n.bit_length(),n_hex_sha256=hashlib.sha256(format(n,'x').encode()).hexdigest(),**row))
                if row['factor'] is not None:
                    print('Factor found',p,sign,row,flush=True)
if __name__=='__main__':
    main()
