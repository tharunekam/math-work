from fractions import Fraction

# From the forced distinct ordinary factors 3,5,7,13.
anchors = (3, 5, 7, 13)
product = Fraction(1)
for p in anchors:
    product *= Fraction(p + 1, p)
assert product == Fraction(128, 65)
assert pow(2, 2, 5) == 4 and pow(2, 6, 13) == 12
assert (5 + 1) % 3 == 0 and (13 + 1) % 7 == 0
upper = Fraction(2, 1) / product * (1 + Fraction(1, 53**10))

# Independent integer recurrences for 53^d and the least strict dyadic majorant.
q = 1
z = 2
first = None
for d in range(1, 115):
    q *= 53
    while z <= q:
        z *= 2
    # The ratio 2^(B+1)/53^d must be >1 and <= upper.
    allowed = z * upper.denominator <= q * upper.numerator
    # Cross-check by constructing the largest permitted integer, not by bit lengths.
    floor_upper = (q * upper.numerator) // upper.denominator
    power = 1
    while 2 * power <= floor_upper:
        power *= 2
    assert allowed == (power > q)
    if allowed:
        first = (d, z.bit_length() - 2)
        break
assert first == (114, 652)
print('anchor Euler product:', product)
print('D=1..113 excluded by exact integer inequalities')
print('first relaxed survivor: D=114, B=652')
print('D=114 is not asserted realizable')
