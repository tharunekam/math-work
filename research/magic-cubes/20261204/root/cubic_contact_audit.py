#!/usr/bin/env python3
"""Independent invariant-differential jets at all 43 old divisor fibers."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def add(a, b, p):
    return [(x + y) % p for x, y in zip(a, b)]

def scale(a, c, p):
    return [x * c % p for x in a]

def multiply(a, b, p):
    n = len(a)
    return [sum(a[j] * b[i-j] for j in range(i+1)) % p for i in range(n)]

def binomial_series(z, exponent, p):
    n = len(z)
    assert z[0] == 0
    power = [1] + [0] * (n-1)
    answer = power[:]
    coefficient = Fraction(1)
    for j in range(1, n):
        power = multiply(power, z, p)
        coefficient = coefficient * (exponent - j + 1) / j
        c = coefficient.numerator * pow(coefficient.denominator, -1, p) % p
        answer = add(answer, scale(power, c, p), p)
    return answer

def jets(point, gaps, p):
    h, j, k, w = point
    if w:
        hsq = [h*h % p, 2*h % p, 1, 0]
        delta = [0, 3*h*h % p, 3*h % p, 1]
        invj = scale(binomial_series(scale(delta, pow(j, -3, p), p), Fraction(-2, 3), p), pow(j, -2, p), p)
        invk = scale(binomial_series(scale(delta, pow(k, -3, p), p), Fraction(-2, 3), p), pow(k, -2, p), p)
        forms = [invj, invk, multiply(hsq, multiply(invj, invk, p), p)]
    else:
        assert h == 1
        invj = scale(binomial_series([0, 0, 0, gaps[0]], Fraction(-2, 3), p), pow(j, -2, p), p)
        invk = scale(binomial_series([0, 0, 0, gaps[1]], Fraction(-2, 3), p), pow(k, -2, p), p)
        forms = [scale(invj, -1, p), scale(invk, -1, p), scale(multiply(invj, invk, p), -1, p)]
    return [[f[n] * pow(n+1, -1, p) % p for f in forms] for n in range(4)]

def rref(matrix, p):
    M = [row[:] for row in matrix]
    pivot, row = [], 0
    for col in range(len(M[0])):
        q = next((i for i in range(row, len(M)) if M[i][col] % p), None)
        if q is None:
            continue
        M[row], M[q] = M[q], M[row]
        M[row] = scale(M[row], pow(M[row][col], -1, p), p)
        for i in range(len(M)):
            if i != row:
                M[i] = add(M[i], scale(M[row], -M[i][col], p), p)
        pivot.append(col)
        row += 1
        if row == len(M):
            break
    return M, pivot

def nullvector(matrix, p):
    reduced, pivot = rref(matrix, p)
    free = [i for i in range(len(matrix[0])) if i not in pivot]
    assert len(free) == 1
    vector = [0] * len(matrix[0])
    vector[free[0]] = 1
    for row, column in enumerate(pivot):
        vector[column] = -reduced[row][free[0]] % p
    return vector

def dot(a, b, p):
    return sum(x*y for x, y in zip(a, b)) % p

def solve(matrix, rhs, p):
    reduced, pivot = rref([row[:] + [b] for row, b in zip(matrix, rhs)], p)
    assert 3 not in pivot
    out = [0] * 3
    for row, col in enumerate(pivot):
        out[col] = reduced[row][3]
    assert [dot(row, out, p) for row in matrix] == rhs
    return out

def exact_generic_defect(labels):
    if len(set(labels)) < 3:
        return any(labels.count(x) == 2 and x >= 54 for x in labels)
    seeds, digits = [], []
    for label in labels:
        seeds.append(label // 27)
        q = label % 27
        digits.append((q // 9, q // 3 % 3, q % 3))
    for i, j in combinations(range(3), 2):
        if seeds[i] == seeds[j] and len({(digits[i][a]-digits[j][a]) % 3 for a in range(3)}) == 1:
            return True
    if len(set(seeds)) == 1:
        for a, b in combinations(range(3), 2):
            if len({(digit[a]-digit[b]) % 3 for digit in digits}) == 1:
                return True
    return False

def orbit_characters(labels):
    assert len(set(label // 27 for label in labels)) == 1 and max(labels) < 54
    digits = [(label % 27 // 9, label // 3 % 3, label % 3) for label in labels]
    for start in range(3):
        others = [i for i in range(3) if i != start]
        diff = [(digits[others[0]][j] - digits[start][j]) % 3 for j in range(3)]
        if all(diff) and len(set(diff)) == 2 and all((digits[others[1]][j] - digits[start][j]) % 3 == 2*diff[j] % 3 for j in range(3)):
            target = [(diff[0]+diff[1]) % 3, (diff[0]+diff[2]) % 3, (diff[1]+diff[2]) % 3]
            assert target.count(0) == 2
            return diff, target
    raise AssertionError("not the required coordinate orbit")

def contact(divisor, labels, p):
    h, j, k, w = next(point for point in divisor if point[3])
    gaps = ((j**3-h**3) % p, (k**3-h**3) % p)
    jet = [jets(point, gaps, p) for point in divisor]
    linear = []
    for i, label in enumerate(labels):
        previous = labels[:i].count(label)
        linear.append(scale(jet[i][previous], (previous+1) * (-1)**previous, p))
    matrix = [list(row) for row in zip(*linear)]
    rank = len(rref(matrix, p)[1])
    if rank == 3:
        return {"order": 1, "rank": 3}
    assert rank == 2 and exact_generic_defect(labels)
    left = nullvector(linear, p)
    if len(set(labels)) < 3:
        repeated = next(i for i, label in enumerate(labels) if labels.count(label) == 2)
        assert divisor[repeated][3] == 0
        q = scale(jet[repeated][3], 2, p)
        obstruction = dot(left, q, p)
        assert obstruction
        return {"order": 2, "rank": 2, "boundary_double_obstruction": obstruction}
    kernel = nullvector(matrix, p)
    quadratic = [sum(jet[i][1][row]*kernel[i]**2 for i in range(3)) % p for row in range(3)]
    obstruction = dot(left, quadratic, p)
    if obstruction:
        return {"order": 2, "rank": 2, "quadratic_obstruction": obstruction}
    source_action, target_action = orbit_characters(labels)
    correction = solve(matrix, scale(quadratic, -1, p), p)
    cubic = [sum(jet[i][2][row]*kernel[i]**3 + 2*jet[i][1][row]*kernel[i]*correction[i] for i in range(3)) % p for row in range(3)]
    obstruction = dot(left, cubic, p)
    assert obstruction
    return {"order": 3, "rank": 2, "quadratic_obstruction": 0,
            "cubic_obstruction": obstruction, "coordinate_phase_action": source_action,
            "target_tangent_characters": target_action}

def main():
    fibers = json.loads((HERE / "cubic_fiber_audit.json").read_text())
    expected = {row[0]: row[-3:] for row in [list(map(int, line.split())) for line in
                 (HERE.parent / "w14_cubic_trace/certificate.tsv").read_text().splitlines()[1:]]}
    results, total = [], Counter()
    for fiber in fibers["fibers"]:
        for target in fiber["targets"]:
            contacts = [contact(divisor, labels, target["p"]) for divisor, labels in
                        zip(target["rational_divisors"], target["old_section_labels"])]
            count = Counter(x["order"] for x in contacts)
            assert [count[i] for i in (1, 2, 3)] == expected[target["trace_index"]]
            total.update(count)
            results.append({"trace_index": target["trace_index"], "p": target["p"],
                            "u": target["u"], "contacts": contacts})
    receipt = {"independent_binomial_series_audit": True, "all_43_trace_fibers_verified": True,
               "local_length_counts": dict(total), "results": results,
               "root_solved": False, "lean_checker_pass": False}
    (HERE / "cubic_contact_audit.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k != "results"}, indent=2))

if __name__ == "__main__":
    main()
