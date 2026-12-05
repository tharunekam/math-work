"""Replay the finite arithmetic used in the free 3-power classification."""
from math import prod


def demand(condition, reason):
    if not condition:
        raise ValueError(reason)


def composite_witness(length):
    """For length > 2 return a rank and a proper factor of its required prime."""
    two_part = length & -length
    if length != two_part:
        return 2 * two_part - 1, (1 << two_part) + 1
    if length == 4:
        return 3, 11
    if length == 8:
        return 1, 7
    if length < 16:
        raise ValueError("The two complete prime chains have no composite term")
    x = pow(2, length, 11)
    rank = next(k for k in range(1, 11) if (1 + pow(2, k, 11) * (x - 1)) % 11 == 0)
    return rank, 11


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def main():
    demand({pow(2, k, 11) for k in range(1, 11)} == set(range(1, 11)), "order modulo 11")
    for length in range(3, 8193):
        rank, divisor = composite_witness(length)
        term = 1 + (2**length - 1) * 2**rank
        demand(1 <= rank <= length and 1 < divisor < term and term % divisor == 0, length)
    demand([[1 + (2**l - 1) * 2**k for k in range(1, l+1)] for l in (1, 2)]
           == [[3], [7, 13]], "surviving chains")
    for n in (6, 60, 90, 87360, 146361946186458562560000):
        factors = factor(n)
        demand(prod(1 + p**e for p, e in factors.items()) == 2*n, n)
        a = factors[2]
        two_part = a & -a
        m = a // two_part
        level = 0
        while m % 3 == 0:
            level += 1
            m //= 3
            x = 2**(two_part * 3**(level-1))
            pending = set(factor(x*x-x+1))
            done = set()
            free = True
            while pending:
                p = pending.pop()
                if factors.get(p, 0) != 1:
                    free = False
                    break
                done.add(p)
                pending.update(set(factor(p+1)) - done - {2})
            expected = two_part == 2 and level == 1 and factors.get(7)==factors.get(13)==1
            demand(free == expected, (n, level))
            if free:
                demand(done == {7, 13}, done)
    print("Exact witnesses checked for L=3 through 8192. Surviving chains [3] and [7, 13].")
    print("All occupied 3-power levels in the five specified unitary perfect numbers agree.")


if __name__ == "__main__":
    main()
