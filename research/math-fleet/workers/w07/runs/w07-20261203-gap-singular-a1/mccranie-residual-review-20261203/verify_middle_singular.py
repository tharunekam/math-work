"""Finite part of the singular-root exclusion for 5 <= p < 100000."""
from math import isqrt

P_STOP = 100_000
# q/p < p^(1/4) < 18 throughout this finite range.
Q_STOP = 18 * P_STOP


def prime_table(stop):
    table = bytearray(b"\1") * stop
    table[:2] = b"\0\0"
    for prime in range(2, isqrt(stop - 1) + 1):
        if table[prime]:
            start = prime * prime
            table[start::prime] = bytes((stop - 1 - start) // prime + 1)
    return table


def main():
    prime = prime_table(Q_STOP)
    p_count = prime_pairs = discriminant_hits = 0
    for p in range(5, P_STOP, 2):
        if not prime[p]:
            continue
        p_count += 1
        a = p * (p - 1)
        F = p**4 + p**3 + p**2 + p + 1
        # u(q+p-1) = p(p-1)+ell, 0<ell<u, q<18p.
        # Hence u > p(p-1)/(19p-1). Iterate only odd u.
        start = a // (19 * p - 1) + 1
        start += 1 - start % 2
        for u in range(start, p // 2 + 1, 2):
            quo, rem = divmod(a, u)
            ell = u - rem
            if rem == 0 or (p >= 100 and ell >= 36):
                continue
            q = quo + 1 - (p - 1)
            if not p < q < 18 * p or q % 12 != 1 or not prime[q]:
                continue
            if p >= 100 and ell * p >= 2 * q:
                continue
            k = p - u - 1
            if k < 3:
                continue
            prime_pairs += 1
            if (3 * k * F + 4 * (k - 1) * (q - 1)) % (q * q):
                continue
            discriminant_hits += 1
            print("discriminant hit:", (k, p, q, ell))
    print("prime p in range:", p_count)
    print("ordered prime pairs after stated filters:", prime_pairs)
    print("singular discriminant hits:", discriminant_hits)
    assert discriminant_hits == 0


if __name__ == "__main__":
    main()
