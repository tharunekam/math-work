"""Check the three-parabola construction by exact integer enumeration."""
from collections import Counter
from itertools import product
from math import isqrt

def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, 1 + isqrt(p)))

def finite_model(p):
    assert p > 7 and is_prime(p) and pow(2, (p-1)//2, p) == p-1
    n = p*p
    coeffs = (2, 3, 3*pow(2, -1, p) % p)
    base = {x + p*((c*x*x) % p) for x in range(p) for c in coeffs}
    values = {x+d for x in base for d in (0, p, n, n+p)}
    counts = Counter(x+y for x,y in product(values, repeat=2))
    minimum = min(counts[z] for z in range(n+p, 2*n+p))
    maximum = max(counts.values())
    assert minimum >= 1 and maximum <= 288 and len(values) <= 12*p
    return p, len(values), minimum, maximum

if __name__ == "__main__":
    print("prime,size,min_on_interval,global_max")
    for p in range(8, 180):
        if is_prime(p) and pow(2,(p-1)//2,p) == p-1:
            print(*finite_model(p), sep=",")
