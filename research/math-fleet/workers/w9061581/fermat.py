"""Finite arithmetic certificates for the Fermat subfamily of OEIS A226014."""
# Factor table: Catherine Cowie, https://64ordle.au/fermat/small/
# The checks establish divisibility and the required order obstruction directly.
FACTORS = {
    5: 6700417,
    6: 274177,
    7: 59649589127497217,
    8: 1238926361552897,
    9: 2424833,
    10: 45592577,
    11: 319489,
    12: 114689,
    13: 2710954639361,
    14: 116928085873074369829035993834596371340386703423373313,
    15: 1214251009,
    16: 825753601,
    17: 31065037602817,
    18: 13631489,
    19: 70525124609,
    21: 4485296422913,
    22: 64658705994591851009055774868504577,
    23: 167772161,
    25: 25991531462657,
    26: 76861124116481,
    27: 151413703311361,
    28: 1766730974551267606529,
    29: 2405286912458753,
    30: 640126220763137,
    31: 46931635677864055013377,
    32: 25409026523137,
}


def odd_part(n):
    return n // (n & -n)


def check_orbits():
    for h in range(1, 257):
        n = (1 << h) + 1
        t = 1
        for j in range(h):
            assert t == n - (1 << (h - j))
            assert (t == 1) == (j == 0)
            t = odd_part(t + n)
        assert t == 1
        possible = (n - 1) % h == 0 and odd_part((n - 1) // h) == 1
        assert possible == (h & (h - 1) == 0)
    print("Closed-form orbit checked at every h from 1 through 256.")


def check_factor(k, q):
    assert pow(2, 1 << k, q) == q - 1
    odd = odd_part(q - 1)
    two = (q - 1) // odd
    y = pow(10, two, q)
    assert pow(y, odd, q) == 1
    print(k, q, two, y, "excludes" if y != 1 else "passes")
    return y != 1


if __name__ == "__main__":
    check_orbits()
    removed = [k for k, q in FACTORS.items() if check_factor(k, q)]
    remaining = [k for k in range(5, 33) if k not in removed]
    assert remaining == [20, 23, 24]
    print("Eliminated:", len(removed), "indices. Unresolved among 5..32:", remaining)
