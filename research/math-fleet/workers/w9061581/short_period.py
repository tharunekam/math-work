"""Compare the short-period bound to the registered first-return definition."""


def odd_part(value):
    return value // (value & -value)


def first_return(n):
    t = 1
    for step in range(1, n + 1):
        t = odd_part(t + n)
        if t == 1:
            return step
    raise AssertionError(n)


def order_two(n):
    t = 1
    for step in range(1, n + 1):
        t = (2 * t) % n
        if t == 1:
            return step
    raise AssertionError(n)


def check_small(limit):
    exceptions = []
    count = 0
    for n in range(3, limit + 1, 2):
        d = order_two(n)
        c = first_return(n)
        q = ((1 << d) - 1) // n
        assert q.bit_count() == c
        if (n - 1) % c or (n - 1) // c < 2 or odd_part((n - 1) // c) != 1:
            continue
        count += 1
        v = (n - 1) & (1 - n)
        if (1 << d) <= n * n:
            h = (n - 1).bit_length() - 1
            assert n == (1 << h) + 1 and odd_part(h) == 1
            assert d == 2 * h
            exceptions.append(n)
        else:
            assert q >= n + v * v - 2
    print("Cycle-ratio candidates among odd n from 3 through", limit, ":", count)
    print("Candidates with 2^d <= n^2:", exceptions)


def check_repunits():
    for h in range(2, 19):
        b = 1 << h
        for k in range(3, 20):
            n = (b ** k - 1) // (b - 1)
            assert first_return(n) == h and order_two(n) == h * k
            assert odd_part(n - 1) > h
            if k % 2:
                n = (b ** k + 1) // (b + 1)
                c = first_return(n)
                assert c == h * k and order_two(n) == 2 * c
                assert (odd_part(n - 1) == odd_part(c)) == (n == 13)
    print("Both repunit formulas checked for 2 <= h <= 18 and 3 <= k <= 19.")


if __name__ == "__main__":
    check_small(4001)
    check_repunits()
