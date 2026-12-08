"""Independently check all nine all-levels receipts. Python standard library."""

from csv import DictReader
from math import gcd, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def verify(j):
    a = 2**j
    exponent = 35 * 2 ** (j + 2)
    # Split a^exponent - (a-1)^exponent into coprime factors.
    b, c = a**35, (a - 1)**35
    factors = [b - c]
    for _ in range(j + 2):
        factors.append(b + c)
        b, c = b * b, c * c
    assert prod(factors) == a**exponent - (a - 1)**exponent
    assert all(gcd(h, f) == 1 for i, f in enumerate(factors) for h in factors[:i])

    # The analytic size bound permits only levels below stop.
    stop = j + 1
    while 5 * 2 ** (stop - j - 1) < j * exponent:
        stop += 1

    values = [1] * stop
    for f in factors:
        residue = pow(53, 35, f)
        for k in range(stop):
            values[k] *= gcd(f, residue + 1)
            residue = residue**2 % f

    with (HERE / f"depth-{j}.tsv").open() as stream:
        rows = list(DictReader(stream, delimiter="\t"))
    assert len(rows) == stop
    tested = 0
    largest_s = 0
    for k, (row, value) in enumerate(zip(rows, values)):
        assert [int(row[key]) for key in ("depth", "level", "gcd")] == [j, k, value]
        assert row["pure_form_divisors_s_q"] == ""
        s = 1
        while (candidate := a * (53**s - 1) + 1) <= value:
            assert value % candidate != 0
            tested += 1
            largest_s = max(largest_s, s)
            s += 1
    return stop, sum(v != 1 for v in values), tested, largest_s, max(values)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O; this verification uses asserts.")
    totals = [verify(j) for j in range(1, 10)]
    print("cells", sum(v[0] for v in totals))
    print("nonunit gcds", sum(v[1] for v in totals))
    print("candidate divisibility tests", sum(v[2] for v in totals))
    print("largest tested s", max(v[3] for v in totals))
    print("largest gcd", max(v[4] for v in totals))
