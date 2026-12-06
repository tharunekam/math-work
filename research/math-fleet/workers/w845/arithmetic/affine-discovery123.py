"""Discover a finite MO 151173 signing and verify it by integer convolution."""
import json
import platform
import time

import numpy as np
import scipy
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

SEED = [
    "+++++-------+-------++++++------+++++++-+++++++----+-+-++--++---++--+----++--+++++++-+-++-++++++--+---+----+---",
    "-+-+-+-++-+-+-+-++-+-+-+-++-++--+--+-++---+--++-+---+--",
    "-++-++-++-++-++-++--+---+--+-+--+-+--",
    "-+-+-+-+-+-+-+++-++----+--+",
    "++++++++--+---++-+----",
    "++---++++++-++++-+",
    "+++++++----+---",
    "-+-+-+-++--++",
    "-+-++-+-++-+"
]


def convolve(rows, horizon, omitted=0):
    product = [1] + [0] * horizon
    for weight, row in enumerate(rows, 1):
        if weight == omitted:
            continue
        updated = [0] * (horizon + 1)
        for index, sign in enumerate(row):
            for degree in range(index * weight, horizon + 1):
                updated[degree] += sign * product[degree - index * weight]
        product = updated
    return product


def search():
    fixed_through, horizon = 79, 123
    rows = [[1] + [1 if char == "+" else -1 for char in word] for word in SEED]
    fixed = [row[:1 + fixed_through // weight] for weight, row in enumerate(rows, 1)]
    base = convolve(fixed, horizon)
    if any(abs(value) > 1 for value in base[:fixed_through + 1]):
        raise ValueError("The fixed prefix must be flat")
    columns = []
    for weight in range(1, 10):
        cofactor = convolve(fixed, horizon, omitted=weight)
        for index in range(fixed_through // weight + 1, horizon // weight + 1):
            columns.append((weight, index, cofactor))
    degrees = range(fixed_through + 1, horizon + 1)
    matrix = np.array([
        [cofactor[degree - weight * index] if degree >= weight * index else 0
         for weight, index, cofactor in columns]
        for degree in degrees
    ], dtype=np.int64)
    baseline = np.array(base[fixed_through + 1:]) + matrix.sum(axis=1)
    parity = baseline % 2
    lower, upper = (baseline - parity) / 2, (baseline + parity) / 2
    started = time.monotonic()
    result = milp(
        np.zeros(len(columns)),
        integrality=np.ones(len(columns)),
        bounds=Bounds(np.zeros(len(columns)), np.ones(len(columns))),
        constraints=LinearConstraint(csc_matrix(matrix), lower, upper),
        options={"time_limit": 60, "presolve": True, "mip_rel_gap": 0},
    )
    receipt = {
        "fixed_through": fixed_through, "horizon": horizon,
        "scipy_status": int(result.status), "message": str(result.message),
        "elapsed_seconds": time.monotonic() - started,
        "scipy_version": scipy.__version__, "numpy_version": np.__version__,
        "python_version": platform.python_version(),
        "negative_result_certified": False, "full_infinite_statement_proved": False,
    }
    if result.x is None:
        return receipt
    bits = np.rint(result.x).astype(int)
    if any(int(bit) not in (0, 1) for bit in bits):
        raise ValueError("The rounded optimizer output is outside the Boolean domain")
    candidate = [row + [0] * (1 + horizon // weight - len(row))
                 for weight, row in enumerate(fixed, 1)]
    for bit, (weight, index, _) in zip(bits, columns):
        candidate[weight - 1][index] = 1 - 2 * int(bit)
    coefficients = convolve(candidate, horizon)
    if any(abs(value) > 1 for value in coefficients):
        raise ValueError("Exact integer convolution rejected the optimizer output")
    receipt.update(
        rows=["".join("+" if sign == 1 else "-" for sign in row[1:])
              for row in candidate],
        coefficients=coefficients,
        counts={str(sign): coefficients.count(sign) for sign in (-1, 0, 1)},
        exact_replay=True,
    )
    return receipt


if __name__ == "__main__":
    print(json.dumps(search(), indent=2))
