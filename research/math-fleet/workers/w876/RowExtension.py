"""Verify the parameter certificate for dyadic difference packings at d=K=2."""
from math import comb, isqrt


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def ruler(width):
    q = (1 + isqrt(1 + 4 * width)) // 2
    while not prime(q):
        q -= 1
    return q


def ceiling(a, b):
    return -(-a // b)


def first_failure(j, old, size, period):
    """Check all breakpoints of the rigorous rotated-row count lower bound."""
    start = 1 << j
    left = start
    for added in range(1, size + 1):
        right = start + added * period // size - 1 if added < size else 2 * start - 1
        if left <= right:
            last_allowed = ((old + added) * (j + 1))**2
            if right > last_allowed:
                return max(left, last_allowed + 1)
            left = right + 1
    assert left == 2 * start


def bound(j, forbidden):
    q = ruler(1 << j)
    k = q - 1
    size = ceiling(k*k, k + 2*forbidden)
    return q, size


def run():
    old, forbidden = 1, 0
    for j in range(1, 60):
        q, size = bound(j, forbidden)
        failure = first_failure(j, old, size, q*(q-1))
        print(j, q, old, forbidden, size, failure-1 if failure else (1 << (j+1))-1)
        if failure:
            return failure-1
        old += size
        forbidden += comb(size, 2)
    raise RuntimeError("Certificate extends beyond the requested computation")


if __name__ == "__main__":
    horizon = run()
    if horizon != 6_410_649_269_476:
        raise RuntimeError(f"Unexpected certified horizon {horizon}")
