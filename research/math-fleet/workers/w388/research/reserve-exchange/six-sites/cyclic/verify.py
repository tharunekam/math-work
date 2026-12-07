"""Check the complete 6-by-6 order-six residue model, using no external packages."""
from itertools import permutations
from math import isqrt
from pathlib import Path
import json

def check():
    cert = json.loads(Path(__file__).with_name("cover-3709.json").read_text())
    lo, hi = cert["interval"]
    primes = [p for p in range(2, cert["cutoff"] + 1)
              if all(p%d for d in range(2, isqrt(p) + 1))]
    fixed = dict(cert["fixed"])
    reserve = cert["reserves"]
    donor = cert["donor"]
    anchors, exposed = cert["anchors"], cert["exposed"]
    assert len(primes) == 518 and len(fixed) == len(cert["fixed"]) == 511
    assert sorted(list(fixed) + reserve + [donor["prime"]]) == primes
    assert all(0 <= r < p for p,r in fixed.items())
    assert all(p*p > hi-lo+1 for p in reserve)
    covered = bytearray(hi+1)
    for p,r in fixed.items():
        for k in range(r,hi+1,p):
            covered[k]=1
    holes = [j for j in range(lo,hi+1) if not covered[j]]
    assert holes == sorted(anchors+exposed) and len(holes) == 12
    assert all(n % donor["prime"] == donor["residue"] for n in exposed)
    assert all(n % donor["prime"] != donor["residue"] for n in anchors)
    assert all(len({n%p for n in anchors}) == 6 for p in reserve)
    assert all([j for j,a in enumerate(anchors) if a%p == n%p] == [(i+r)%6]
               for i,n in enumerate(exposed) for r,p in enumerate(reserve))
    missed = [0]*7
    for assigned in permutations(anchors):
        residual = [n for n in exposed if all((n-a)%p for p,a in zip(reserve,assigned))]
        missed[len(residual)] += 1
    assert missed == cert["missed_sites_histogram"] == [0,144,324,216,30,6,0]
    print(json.dumps({"primes":len(primes),"holes":holes,"missed":missed}))

if __name__ == "__main__":
    check()
