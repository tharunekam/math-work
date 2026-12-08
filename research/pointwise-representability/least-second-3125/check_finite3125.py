"""Independent finite lower bound using all positive smooth roots through sqrt(n)."""
from math import isqrt

N = 582_782_865_204_055
X = 19_385_698
Y = 14_386_715
INERT = [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 83, 103, 131, 139, 1307, 1747]


def smooth_roots(odd_base, limit):
    power = 1
    while power <= limit:
        root = power
        while root <= limit:
            yield root
            root *= 2
        power *= odd_base


def has_obstruction(residual):
    if residual % 8 in {3, 6, 7}:
        return True
    if not residual:
        return False
    for prime in INERT:
        number = residual
        valuation = 0
        while number % prime == 0:
            number //= prime
            valuation += 1
        if valuation % 2:
            return True
    return False


assert N == 1 + 3125**2 + X**2 + Y**2 and 3125 == 5**5
assert all(p%4 == 3 and all(p%d for d in range(2, isqrt(p)+1)) for p in INERT)
checked = 0
for first in smooth_roots(3, isqrt(N)):
    for second in smooth_roots(5,3124):
        rem = N - first**2 - second**2
        if rem >= 0:
            assert has_obstruction(rem), (first,second)
            checked += 1
print(f"Checked all {checked} size-feasible pairs with second restricted root below 3125.")
