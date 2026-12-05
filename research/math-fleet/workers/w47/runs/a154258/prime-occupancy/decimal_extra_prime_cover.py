"""Replay the finite local hypotheses for the 21-prime short-window result."""
from math import gcd

PERIODS = (
    (13, 28), (37, 76), (59, 58), (157, 316), (179, 178),
    (193, 388), (269, 268), (277, 556), (373, 748), (397, 796),
    (457, 916), (479, 478), (613, 1228), (619, 206), (673, 1348),
    (677, 452), (719, 718), (733, 1468), (757, 1516),
)


def primality(p):
    return p >= 2 and all(p % i for i in range(2, p) if i * i <= p)


def residues(modulus, length):
    values = []
    a, b = 0, 1
    for _ in range(length):
        values.append(a)
        a, b = b, (a + b) % modulus
    return values


def main():
    odd_period_product = 1
    print("p T parity_classes odd_part smallest_number_of_index_pairs")
    for p, period in PERIODS:
        assert primality(p)
        two_part = period & -period
        odd_part = period // two_part
        assert two_part in (2, 4) and gcd(odd_part, 30 * odd_period_product) == 1
        assert all(period % ell for ell, _ in PERIODS)
        odd_period_product *= odd_part
        mod = residues(p, period + 2)
        assert (mod[period], mod[period + 1]) == (0, 1)
        assert all((mod[j], mod[j + 1]) != (0, 1) for j in range(1, period))
        lift = residues(p * p, 2 * period)
        smallest = period * period
        for sc in range(0, two_part, 2):
            for tc in range(two_part):
                count = [0] * p
                for s in range(sc, period, two_part):
                    difference = (lift[s + period] - lift[s]) % (p * p)
                    assert difference % p == 0
                    if difference == 0:
                        continue
                    for t in range(tc, period, two_part):
                        count[(mod[s] + mod[t] ** 2) % p] += 1
                smallest = min(smallest, min(count))
        assert smallest > 0, (p, smallest)
        print(p, period, two_part, odd_part, smallest)
    print("all local covering and lifting hypotheses verified")


if __name__ == "__main__":
    main()
