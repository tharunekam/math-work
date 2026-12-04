"""Verify the remaining single-pin lower bounds needed for two arbitrary regular polygons."""
import json
import sys
from collections import Counter
from pathlib import Path
from mpmath import iv
from sympy import QQ

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / 'dihedral'))
from two_rings import distinct_lb, trig_cos


def test(m):
    # The near-order Fourier and large-gap proofs handle all pairs except these.
    others = [a for a in range(3, m) if m - a < 24 and a < 2 * (m-a) + 5 and a+m >= 16]
    if not others:
        return None
    target = max((m+a)//2 for a in others)
    angles = list(range(0, m+1, 2)) if m%2 else list(range(1, m+1, 2))
    cosines = [trig_cos(j,m) for j in angles]
    old = [2-2*trig_cos(2*j,m) for j in range(1,m//2+1)]
    exact = None
    stats = Counter()
    unresolved = []
    minimum = m
    for i, chord in enumerate(old, 1):
        for theta, c in zip(angles, cosines):
            disc = c*c-1+chord
            if disc.b < 0:
                stats['no_real_radius'] += 1
                continue
            # Physical radii at zero and ±1 are excluded separately by exact substitution.
            if disc.a <= 0:
                if exact is None:
                    exact = QQ.cyclotomic_field(2*m)
                w = exact.unit
                tc = w**theta + w**((-theta)%(2*m))
                a = 2-w**(2*i)-w**((-2*i)%(2*m))
                assert not tc*tc-4+4*a, (m,i,theta)
                root = iv.mpf(0)
                signs = [1]
            else:
                root = iv.sqrt(disc)
                signs = [-1,1]
            for sign in signs:
                r = c+sign*root
                if not m%2 and r.b < 0:
                    stats['negative_even_radius'] += 1
                    continue
                if any(r.a <= s <= r.b for s in (-1,0,1)):
                    # r=s iff s is a root of the defining quadratic in the correct branch.
                    if exact is None:
                        exact = QQ.cyclotomic_field(2*m)
                    w = exact.unit
                    tc = w**theta + w**((-theta)%(2*m))
                    a = 2-w**(2*i)-w**((-2*i)%(2*m))
                    skip = False
                    for s in (-1,0,1):
                        if not (r.a <= s <= r.b):
                            continue
                        if s*s-tc*s+1-a:
                            continue
                        if ((sign==-1 and s<c.a) or (sign==1 and s>c.b) or not (2*s-tc)):
                            stats['center_or_on_circumcircle'] += 1
                            skip = True
                            break
                    if skip:
                        continue
                sq = r*r
                pins = [1+sq-2*r*v for v in cosines]
                lower = distinct_lb([*old,*pins])
                minimum = min(minimum, lower)
                stats['interval_distinctness_checks'] += 1
                if lower < target:
                    unresolved.append([i,theta,sign,lower])
    return {'order':m,'smaller_orders':others,'target':target,'minimum_certified':minimum,
            'stats':dict(stats),'unresolved':unresolved}


if __name__ == '__main__':
    for order in range(33,74):
        record=test(order)
        if record:
            assert not record['unresolved'], record
            print(json.dumps(record),flush=True)
