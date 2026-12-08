"""Exact split-prime sieve for eleven concyclic sites in eight distances."""
from collections import Counter

CASES = [(11, 67, 3, 10), (12, 73, 7, 10), (13, 53, 4, 9),
         (14, 29, 2, 10), (15, 31, 3, 8), (16, 97, 19, 5),
         (17, 103, 3, 4)]


def check(n, prime, root):
    assert all(prime % d for d in range(2, 1 + int(prime ** 0.5)))
    assert pow(root, 2*n, prime) == 1
    assert all(pow(root, k, prime) != 1 for k in range(1, 2*n))

    def trace(k):
        return (pow(root, k % (2*n), prime) + pow(root, (-k) % (2*n), prime)) % prime

    old = {(2 - trace(2*k)) % prime for k in range(1, n//2 + 1)}
    assert len(old) == n//2 and 0 not in old
    maximum = 0
    for j in range(n):
        for t in range(1, prime):
            if (t == 1 and j % 2 == 0) or (t == prime-1 and (n+j) % 2 == 0):
                continue
            counts = Counter((1 + t*t - t*trace(2*a-j)) % prime for a in range(n))
            kept = sum(counts[v] for v in old)
            fresh = sorted((v for key, v in counts.items() if key not in old), reverse=True)
            maximum = max(maximum, kept + sum(fresh[:8-len(old)]))
    return maximum


if __name__ == "__main__":
    for n, p, g, expected in CASES:
        actual = check(n, p, g)
        assert actual == expected, (n, p, g, expected, actual)
        print(n, p, g, actual)
