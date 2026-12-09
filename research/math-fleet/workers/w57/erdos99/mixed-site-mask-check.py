from itertools import product
from collections import Counter

pairs = Counter()
for b in product(range(2), repeat=6):
    c = sum(b[i] and b[(i+1)%6] for i in range(6))
    z = sum(not b[i] and not b[(i+1)%6] for i in range(6))
    h = int(z == 0)
    assert 5*c + 3*z <= 18 + 12*h, (b,c,z,h)
    pairs[c,z] += 1
print("64 masks checked; (occupied pairs, missing pairs):", sorted(pairs.items()))
