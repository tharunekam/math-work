"""Verify the rational series and rigorous growth interval for triangular decimal suffixes."""
from itertools import product
from pathlib import Path
import argparse
import json


def transitions():
    # For each terminal mirror pair, one representative digit is sufficient.
    rows = []
    for state in range(32):
        starts = [d for d in range(10) if state & (1 << min(d, 9 - d))]
        rows.append([
            sum(1 << end for end in range(5) if any(abs(x - end) == step for x in starts))
            for step in range(10)
        ])
    return rows


def advance(matrix, vector):
    return [sum(vector[t] for t in row) for row in matrix]


def reachable(matrix, start):
    reached = {start}
    for _ in range(31):
        reached.update(t for s in list(reached) for t in matrix[s] if t)
    return reached


def determinant(matrix, prime):
    matrix = [[x % prime for x in row] for row in matrix]
    result = 1
    for i in range(len(matrix)):
        pivot = next(j for j in range(i, len(matrix)) if matrix[j][i])
        if pivot != i:
            matrix[pivot], matrix[i] = matrix[i], matrix[pivot]
            result = -result
        top = matrix[i][i]
        result = result * top % prime
        inverse = pow(top, -1, prime)
        for k in range(i + 1, len(matrix)):
            scale = matrix[k][i] * inverse % prime
            for j in range(i, len(matrix)):
                matrix[k][j] = (matrix[k][j] - scale * matrix[i][j]) % prime
    return result % prime


def verify():
    spec = json.loads(Path(__file__).with_name("recurrence.json").read_text())
    q = list(map(int, spec["denominator"]))
    p = list(map(int, spec["numerator"]))
    order = len(q) - 1
    rows = transitions()
    states = set(range(1, 32))
    assert all(reachable(rows, start) == states for start in states)
    assert all(rows[start][0] == start for start in states)
    history = [[int(bool(s & 27)) for s in range(32)]]
    for _ in range(121):
        history.append(advance(rows, history[-1]))
    count = [v[-1] for v in history]
    assert count[:order] == list(map(int, spec["initial"]))
    # The residual of the proposed recurrence is a fixed vector whose start
    # coordinate vanishes. Applying the transfer operator preserves that fact.
    defect = [sum(q[order - i] * history[i][s] for i in range(order + 1)) for s in range(32)]
    assert advance(rows, defect) == defect and defect[31] == 0
    convolution = [sum(q[i] * count[n-i] for i in range(min(n,order)+1)) for n in range(len(count))]
    assert convolution[:order] == p and not any(convolution[order:])
    hankel = [[count[i+j] for j in range(order)] for i in range(order)]
    det = determinant(hankel, 1000003)
    assert det == spec["hankel_det_mod_1000003"] == 328504
    lo, hi, unit = (int(spec[name]) for name in ("lo", "hi", "scale"))
    vector, image = history[120], history[121]
    assert all(0 < vector[s] and lo * vector[s] < unit * image[s] < hi * vector[s] for s in states)
    # An independent uncompressed check enumerates actual input digit sequences.
    for k in range(5):
        ordinary = set()
        terminal = set()
        for digits in product(range(10), repeat=k+1):
            word = tuple(abs(a-b) for a,b in zip(digits, digits[1:]))
            ordinary.add(word)
            if digits[-1] in (0,1,5,6):
                terminal.add(word)
        assert len(ordinary) == int(spec["all"][k])
        assert len(terminal) == count[k]
    return rows, history, defect, {
        "nonempty_states":31, "all_communicate":True, "order":order, "hankel_determinant":det,
        "root_interval_numerators":[lo,hi], "root_interval_denominator":unit,
        "counts_through_six":count[:7], "precision_for_positive_vector":120,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    _, _, _, receipt = verify()
    encoded = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    print(encoded, end="")
