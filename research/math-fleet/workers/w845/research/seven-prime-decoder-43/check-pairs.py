"""Direct arbitrary-integer verification of all lower-bound witnesses."""
import itertools
import math
import sys
from pathlib import Path

N = 43
parts = [1] + [0] * N
for w in range(1, 10):
    for j in range(w, N + 1):
        parts[j] += parts[j - w]
sites = [j for j in range(1, N + 1) if parts[j] % 2]
rough = [j for j in range(1, N + 1) if math.gcd(j, 210) == 1]
assert len(sites) == 19 and len(rough) == 11

def signed_coefficients(mask):
    assert 0 <= mask < 2**len(sites)
    a = [1] + [0] * N
    for bit, site in enumerate(sites):
        a[site] = -1 if mask & (1 << bit) else 1
    return a

def same_log_derivatives(a, b, observed):
    # Form A'/A - B'/B by clearing the denominators and then formal division.
    ab = [sum(a[k] * b[n-k] for k in range(n+1)) for n in range(N+1)]
    numerator = [sum((2*k-n)*a[k]*b[n-k] for k in range(n+1)) for n in range(N+1)]
    quotient = []
    for n in range(N+1):
        quotient.append(numerator[n] - sum(ab[k] * quotient[n-k] for k in range(1,n+1)))
    return all(quotient[k] == 0 for k in observed)

expected = {sum(1 << i for i in indices) for indices in itertools.combinations(range(len(rough)),6)}
lines = Path(sys.argv[1]).read_text().splitlines()
for line in lines:
    subset, left, right = map(int, line.split())
    assert subset in expected and left != right
    expected.remove(subset)
    observed = [r for i,r in enumerate(rough) if subset & (1 << i)]
    assert same_log_derivatives(signed_coefficients(left), signed_coefficients(right), observed)
assert not expected and len(lines) == 462
print("independent_arbitrary_integer_pairs", len(lines))
