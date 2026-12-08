"""Exact integer exploration for the combined residual and dyadic recurrence.

The calculation is a proof-search handoff. The combined recurrence and its
application to an actual factorization have not been formalized in Lean.
"""
from bisect import bisect_right
from functools import cache
import json

BASE = 53
RATE = 5001
CLIP = 64
ORDINARY = 34359738370
LARGE = 786432000000002
POWERS = [BASE**i for i in range(128)]


def loss(coefficient):
    index = bisect_right(POWERS, coefficient) - 2
    assert BASE**(index+1) <= coefficient < BASE**(index+2)
    return index


@cache
def fine(r, b):
    half_inverse = pow(BASE, -b, 262144)
    whole_inverse = pow(BASE, -b, 1048576)
    row = max(2501, half_inverse)
    complement = min(whole_inverse, 3*whole_inverse % 1048576)
    assert complement > 0
    row_rate = 2*row-1
    return row_rate, loss((BASE*complement-1)*row_rate*RATE**(r-1))


def envelope(m, cap, minimum, t, even):
    upper = cap
    for r in range(t, 0, -1):
        greatest = min(m//3, max(0, upper-loss(52*RATE**r)))
        step = 2 if even else 1
        greatest -= greatest % step
        if greatest <= CLIP:
            while greatest > 0:
                rate, sharper = fine(r, greatest)
                if (greatest+sharper <= upper
                        and 2*minimum*rate*RATE**(t-1) <= BASE**cap+1):
                    break
                greatest -= step
        upper += greatest
    return upper


CASES = (
    (262144, 41, ORDINARY, False, 214389, 15),
    (786432, 45, ORDINARY, False, 749600, 17),
    (262144, 43, LARGE, False, 259445, 15),
    (786432, 46, LARGE, False, 626720, 17),
    (262144, 44, LARGE, True, 259476, 15),
    (786432, 46, LARGE, True, 606272, 16),
)


def main():
    cases = []
    for m, cap, minimum, even, expected, attains in CASES:
        rows = []
        t = 0
        while 2*minimum*RATE**t <= BASE**cap+1:
            rows.append(envelope(m, cap, minimum, t, even))
            t += 1
        assert max(rows) == expected == rows[attains] and expected < m
        cases.append(dict(m=m, cap=cap, minimum=minimum, even=even, last_count=t-1,
                          envelopes=rows, maximum=expected, reaches_maximum_at=attains))
    print(json.dumps(dict(status='UNFORMALIZED', scalar=RATE, clip=CLIP, cases=cases), indent=2))


if __name__ == '__main__':
    main()
