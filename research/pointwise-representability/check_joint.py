from math import isqrt


def powers(base, bound):
    number = 1
    while number * number <= bound:
        yield number
        number *= base


def pairs_with_witness(n):
    assert n % 8 == 7
    for r_odd in powers(3, n):
        for s_odd in powers(5, n):
            for r, s in [(r_odd, s_odd), (2 * r_odd, s_odd), (r_odd, 2 * s_odd)]:
                residual = n - r * r - s * s
                if residual < 0:
                    continue
                for x in range(isqrt(residual // 2) + 1):
                    y = isqrt(residual - x * x)
                    if x * x + y * y == residual:
                        yield r, s, x, y
                        break


if __name__ == "__main__":
    assert list(pairs_with_witness(4_652_023)) == [
        (3, 25, 645, 2058),
        (81, 250, 459, 2091),
    ]
    assert list(pairs_with_witness(9_990_895)) == [
        (18, 3125, 189, 435),
        (27, 3125, 246, 405),
        (81, 250, 135, 3147),
        (162, 3125, 99, 435),
    ]
    print("Both complete pair lists and all six explicit witnesses verified.")
