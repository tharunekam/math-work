from fractions import Fraction

# Strict upper endpoint; larger than the actual Euler cap.
cap = Fraction(65, 64) * (1 + Fraction(1, 53**10))
ratios = {d: Fraction(1 << (53**d).bit_length(), 53**d)
          for d in range(1, 250)}
checked = 0
survivors = []
for total in range(2, 251):
    for d in range(1, total // 2 + 1):
        other = total - d
        if total < 250:
            checked += 1
            assert ratios[d] * ratios[other] >= cap, (d, other)
        elif ratios[d] * ratios[other] < cap:
            survivors.append((d, other))
assert survivors == [(114, 136), (125, 125)]
print('Excluded unordered positive pairs with sum <250:', checked)
print('First relaxed survivors at sum 250:', survivors)

# Independent integer-interval test: compute strict upper dyadic
# exponent for the whole product; generate individual lower powers
# by doubling rather than bit_length or rational comparisons.
p = 65 * (53**10 + 1)
q = 64 * 53**10
mins = {}
y = 1
for d in range(1, 250):
    x = 53**d
    while y <= x:
        y *= 2
    mins[d] = y
checked2 = 0
survivors2 = []
for total in range(2, 251):
    ceiling = (p * 53**total - 1) // q
    for d in range(1, total // 2 + 1):
        possible = mins[d] * mins[total - d] <= ceiling
        if total < 250:
            checked2 += 1
            assert not possible, (d, total - d)
        elif possible:
            survivors2.append((d, total - d))
assert checked2 == checked and survivors2 == survivors
print('Independent integer interval agrees on all pairs.')
# Total forest width B satisfies 2^(B+1) > 53^250.
assert 2**1431 < 53**250 < 2**1432
# The four outside anchors consume seven more dyadic units.
assert 1431 + 7 == 1438
assert 1434 < 1438 <= 1446 and 1446 % 12 == 6
print('Necessary total forest width >=1431; binary exponent >=1446.')
