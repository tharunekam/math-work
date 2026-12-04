"""Exact rational comparison for every possible block size on 24 vertices."""
from fractions import Fraction
from math import comb
import hashlib
import json
from pathlib import Path

here = Path(__file__).parent
n = 24
triangle_rank = comb(n-1,3)
edges = comb(n,2)
alpha = Fraction(n-3,n)
max_ratio = Fraction(0)
worst_h = None
for h in range(1, triangle_rank+1):
    base, extra = divmod(3*h,edges)
    collisions = edges*base*(base-1) + 2*base*extra
    z = Fraction(collisions,2*n*n)
    # exp(-z) <= (1+z/256)^(-256) by log(1+x) <= x.
    upper = (6*alpha)**h * Fraction(35,36)**(h-1) / (1+z/256)**256
    binary_rank = (2*h+6)//7
    lower = 9 * 4**h * Fraction(3,2)**(2*binary_rank)
    ratio = upper/lower
    assert ratio < 1, h
    if ratio>max_ratio:
        worst_h=h;max_ratio=ratio
ceiling_thousandths = -((-max_ratio.numerator*1000)//max_ratio.denominator)
receipt={
    'vertices_in_pair':n,'prescribed_apex_vertices_in_original':n+1,
    'through_block_order':triangle_rank,'passed_all_block_orders':True,
    'max_ratio_attained_at_h':worst_h,'proved_ratio_upper_bound_thousandths':ceiling_thousandths,
    'exact_checks':triangle_rank,'arithmetic':'fractions.Fraction; strict integer cross-multiplication',
    'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
(here/'projector-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
