"""Check every smooth divisor moment after an integer semiprime trade."""

from math import isqrt


def check(height: int, cutoff: int, level: int) -> None:
    assert 1 < cutoff < height < cutoff**2 and 1 <= level <= height
    prime = [True] * (height + 1)
    prime[:2] = [False, False]
    for p in range(2, isqrt(height) + 1):
        if prime[p]:
            for n in range(p * p, height + 1, p):
                prime[n] = False
    primes = [p for p in range(2, height + 1) if prime[p]]
    small = [p for p in primes if p <= cutoff]
    survivors = [1] + [p for p in primes if p > cutoff]
    pairs = [(p, q) for i, p in enumerate(small) if p * p < height
             for q in small[i + 1:] if level < p * q <= height]
    assert len(pairs) >= len(survivors)
    mass = [0] + [1] * height
    for s, (p, q) in zip(survivors, pairs):
        mass[s] -= 1
        mass[p * q] -= 1
        mass[p] += 1
        mass[q] += 1
    assert min(mass) >= 0 and sum(mass[n] for n in survivors) == 0
    smooth = [True] * (level + 1)
    for p in primes:
        if cutoff < p <= level:
            for n in range(p, level + 1, p):
                smooth[n] = False
    tested = 0
    for d in range(1, level + 1):
        if smooth[d]:
            assert sum(mass[d::d]) == height // d, d
            tested += 1
    print(f"H={height} x={cutoff} D={level} survivors={len(survivors)} "
          f"eligible_pairs={len(pairs)} exact_moments={tested} survivor_mass=0")


if __name__ == "__main__":
    check(1024, 256, 256)
    check(100000, 10000, 25000)
