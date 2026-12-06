"""Compare both closed valuations with exact integer Rule 30 orbits."""
import json


def step(n):
    return (n >> 1) ^ (n | (n << 1))


def check(limit):
    histogram = {}
    parities = {"even": 0, "odd": 0}
    largest = {"d": -1}
    observations = 0
    for n in range(1, limit+1):
        alternate = bool(n & 2)
        marker = 3*n + (-1 if alternate else 1)
        d = (marker & -marker).bit_length() - 1
        x, even_white = n, False
        for t in range(d+1):
            expected = 1 - (t % 2) if alternate else 1
            assert ((x & 1) == expected) == (t < d)
            even_white |= t % 2 == 0 and x % 2 == 0
            x = step(x)
            observations += 1
        assert even_white == (d % 2 == 0)
        histogram[d] = histogram.get(d, 0) + 1
        if n % 2:
            parities["odd" if d % 2 else "even"] += 1
        if d > largest["d"]:
            largest = {"n": n, "d": d, "marker": marker}
    return {"tested": limit, "cells": observations, "bins": histogram,
            "odd_initial_first_mismatch_parity": parities, "largest": largest}


if __name__ == "__main__":
    print(json.dumps(check(65536), indent=2))
