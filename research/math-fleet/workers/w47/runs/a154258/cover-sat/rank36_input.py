"""Generate the exact finite submatrix of the height-bounded even SAT instance."""
from cover import FAMILIES, shifts_for
from math import prod

parity, _, primes = FAMILIES['rank36-even']
shifts = shifts_for(parity, 4*prod(primes)-4,156)
assert len(shifts)==10764 and max(shifts)<4*prod(primes)-4
print(len(shifts),len(primes))
for p in primes:
    ids = {}
    row = [ids.setdefault(u%p,len(ids)) for u in shifts]
    print(len(ids),*row)
