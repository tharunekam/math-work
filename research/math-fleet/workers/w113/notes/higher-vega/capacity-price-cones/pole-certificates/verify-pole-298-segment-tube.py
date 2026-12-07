"""Recompute the coefficient bound and exact ambient tube from the physical source."""
from fractions import Fraction
from pathlib import Path
from math import comb
import json
import sys

source=json.loads((Path(sys.argv[1])/'original.json').read_bytes())
rays=source['V']
assert len(rays)==14367 and comb(len(rays),2)==103198161
B=max(map(sum,rays))
assert B==280 and min(map(sum,rays))>0
H=2000*B**2
# The three coefficients of 4M² −25zᵀAz.
degree_bounds=[4+25*3**2, 8+25*2*3*6, 4+25*6**2]
assert degree_bounds==[229,908,904]
assert 2*max(degree_bounds)*B**2 < H
g=Fraction(1,2400*B**2*H**5)
assert 0<g<Fraction(1,6)-Fraction(19,115)==Fraction(1,690)
print(json.dumps(dict(primitive_rays=len(rays),all_segments=comb(len(rays),2),
                       largest_primitive_mass=B,integer_height=H,tube_TV=str(g),
                       deficit_after_perturbation_outside_thick_cores=str(g/2)),indent=2))
