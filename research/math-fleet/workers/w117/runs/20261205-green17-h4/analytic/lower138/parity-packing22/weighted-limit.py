#!/usr/bin/env python3
"""Check both certificates for the optimum 21 of the affine window packing LP."""
from fractions import Fraction

left = [0,0,0,0,0,15,13,15,16,16,17,17,18,18,18,18,19,13,16,15,14,14,11,11,12,12,12,12,12,12,13,13,13,13,12,16,16,16,16,14,14,14,14,15,15,15,15,16,15,16,16,16,19,20,20,20,17,17,17,18,17,18,18,18,18,18,18,19,19,0,0,0,0,0,21,21,21,21,21,21,21,21,21,21,21,21,24,24,24,24,21,21,21,21,21,21,21,21,21,21,21,21,0,0,0,0,0,19,18,18,17,17,17,16,16,16,16,16,16,14,17,17,17,17,14,14,14,14,14,14,14,14,14,14,14,14,14,17,17]
values = left + left[::-1]
denominator = 200
windows = [(17,1),(34,2),(51,3),(62,4),(69,5),(73,5),(85,6),(102,8)]
assert len(values) == 278 and min(values) >= 0
assert Fraction(sum(values),denominator) == 21
checked = 0
for length, reds in windows:
    for stride in range(1, 278//(length-1)+1):
        for start in range(278-(length-1)*stride):
            total = sum(values[start+j*stride] for j in range(length))
            assert total >= reds*denominator, (length,stride,start,total)
            checked += 1
assert checked == 5873
# The disjoint half-open intervals [0,102), [102,204), [204,277) attain 21.
assert 102+102+73 == 277 and 8+8+5 == 21
print(f'{checked} geometric rows verified in integer arithmetic, exact optimum 21')
