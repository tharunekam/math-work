"""Exact rational squared-side regression tests for periodic-edge-energy.md."""
import hashlib
import json
import platform
from pathlib import Path


def area_gap(H, L, numerator, k):
    # A^2=H/(16L^2); test A >= sqrt(3)/4+numerator/(kL).
    q = k*k*(H-3*L*L)-16*numerator*numerator
    return q >= 0 and q*q >= 192*k*k*L*L*numerator*numerator


def main():
    counts = dict(triangles=0, short_edges=0, near_edges=0,
                  long_acute_edges=0, near_faces=0, long_120_faces=0)
    for L in (10, 20, 40):
        for x in range(L, 4*L+1):
            for y in range(x, 4*L+1):
                for z in range(y, 4*L+1):
                    H = 4*x*y-(x+y-z)**2
                    if H <= 0 or x*y*z > L*H:
                        continue
                    counts['triangles'] += 1
                    assert H >= 3*L*L, (L,x,y,z,'area floor')
                    for a,b,c in ((x,y,z),(x,z,y),(y,z,x)):
                        if c <= 2*L:
                            assert area_gap(H,L,c-L,15), (L,a,b,c,'short')
                            counts['short_edges'] += 1
                        if 400*c <= 441*L:
                            assert area_gap(H,L,c-L,8), (L,a,b,c,'near')
                            counts['near_edges'] += 1
                        if c >= 2*L and a+b >= c:
                            assert H >= 4*L*(c-L), (L,a,b,c,'long area')
                            assert area_gap(H,L,c-L,15), (L,a,b,c,'long gap')
                            counts['long_acute_edges'] += 1
                    if 400*z <= 441*L:
                        assert area_gap(H,L,x+y+z-3*L,9), (L,x,y,z,'face')
                        counts['near_faces'] += 1
                    if x==y==L and z==3*L:
                        # Area floor is tight despite a long edge. The opposite
                        # face of any Delaunay edge must be handled separately.
                        assert H == 3*L*L and not area_gap(H,L,z-L,15)
                        counts['long_120_faces'] += 1
    return counts


if __name__ == '__main__':
    counts = main()
    receipt = dict(python=platform.python_version(),
                   command='python /mnt/data/w57-periodic-edge-energy-check.py',
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   exit=0, discrepancies=0, **counts,
                   scope='Exact finite squared-side tests; not a proof of Delaunay topology or of the root.')
    print(json.dumps(receipt, indent=2))
