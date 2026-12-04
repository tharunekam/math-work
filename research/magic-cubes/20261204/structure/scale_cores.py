"""Produce primitive integer six-root configurations for the exact homothetic pair matches."""
from fractions import Fraction as F
from math import gcd,lcm
from pathlib import Path
from homothetic import iroot
from functools import reduce
import sys
def cores(src):
    seen=set()
    for row in Path(src).open():
        d,e,l,a,b=map(F,row.split())
        cols=(a,b)
        roots=[tuple(iroot(x**3+s) for x in cols) for s in sorted((0,d,e/l**3))]
        den=lcm(*(q.denominator for r in roots for q in r))
        flat=tuple(int(q*den) for r in roots for q in r)
        g=reduce(gcd,flat)
        ns=tuple(x//g for x in flat)
        assert ns not in seen and len(set(ns))<=6
        seen.add(ns)
        yield ns
if __name__=='__main__':
    for ns in cores(sys.argv[1]):print(*ns)
