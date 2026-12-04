#!/usr/bin/env python3
"""Independent enumeration of the 43 certified Sym^3 residue fibers.

Polynomial-basis fields, explicit Frobenius, and all divisor splitting types.
No imports from the author's arithmetic or enumeration code.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
AXES = ((0, 1), (0, 2), (1, 2))

class Field:
    def __init__(self, p, degree):
        self.p, self.degree, self.q = p, degree, p ** degree
        self.eta = (-1) % p if degree == 2 else next(
            (a for a in range(p - 1, 1, -1) if pow(a, (p - 1) // 3, p) != 1), 0)
        self.inverses = np.array([0] + [pow(a, -1, p) for a in range(1, p)], dtype=np.int64)
        self.elements = np.arange(self.q, dtype=np.int64)
        self.cubes = self.mul(self.mul(self.elements, self.elements), self.elements)
        self.roots = np.full((self.q, 3), -1, dtype=np.int64)
        counts = np.zeros(self.q, dtype=np.int64)
        for value, cube in enumerate(self.cubes):
            self.roots[cube, counts[cube]] = value
            counts[cube] += 1
        assert max(counts) == 3

    def parts(self, x):
        x = np.asarray(x, dtype=np.int64)
        return x % self.p, (x // self.p) % self.p, x // (self.p ** 2)

    def pack(self, a, b=0, c=0):
        p = self.p
        return a % p + p * (b % p) + p ** 2 * (c % p)

    def add(self, x, y):
        if self.degree == 1:
            return (x + y) % self.p
        a, b, c = self.parts(x)
        d, e, f = self.parts(y)
        return self.pack(a + d, b + e, c + f)

    def neg(self, x):
        if self.degree == 1:
            return -x % self.p
        a, b, c = self.parts(x)
        return self.pack(-a, -b, -c)

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def mul(self, x, y):
        if self.degree == 1:
            return np.asarray(x, dtype=np.int64) * y % self.p
        a, b, c = self.parts(x)
        d, e, f = self.parts(y)
        if self.degree == 2:
            return self.pack(a * d + self.eta * b * e, a * e + b * d)
        return self.pack(a * d + self.eta * (b * f + c * e),
                         a * e + b * d + self.eta * c * f,
                         a * f + b * e + c * d)

    def inverse(self, x):
        if self.degree == 1:
            return self.inverses[x]
        a, b, c = self.parts(x)
        if self.degree == 2:
            n = self.inverses[(a * a - self.eta * b * b) % self.p]
            return self.pack(a * n, -b * n)
        eta = self.eta
        norm = (a ** 3 + eta * b ** 3 + eta ** 2 * c ** 3 - 3 * eta * a * b * c) % self.p
        n = self.inverses[norm]
        return self.pack((a * a - eta * b * c) * n,
                         (eta * c * c - a * b) * n,
                         (b * b - a * c) * n)

    def div(self, x, y):
        return self.mul(x, self.inverse(y))

    def frobenius(self, x):
        if self.degree == 1:
            return x
        a, b, c = self.parts(x)
        if self.degree == 2:
            return self.pack(a, -b)
        rho = pow(self.eta, (self.p - 1) // 3, self.p)
        return self.pack(a, rho * b, rho ** 2 * c)

def add_points(F, left, right):
    ax, ay, bx, by = np.broadcast_arrays(*left, *right)
    ao, bo = ax < 0, bx < 0
    ax0, ay0 = np.where(ao, 0, ax), np.where(ao, 0, ay)
    bx0, by0 = np.where(bo, 0, bx), np.where(bo, 0, by)
    same = ax0 == bx0
    vertical = same & (F.add(ay0, by0) == 0) & ~ao & ~bo
    numerator = np.where(same, F.mul(3, F.mul(ax0, ax0)), F.sub(by0, ay0))
    denominator = np.where(same, F.mul(2, ay0), F.sub(bx0, ax0))
    slope = F.div(numerator, denominator)
    xx = F.sub(F.sub(F.mul(slope, slope), ax0), bx0)
    yy = F.sub(F.mul(slope, F.sub(ax0, xx)), ay0)
    xx, yy = np.where(vertical, -1, xx), np.where(vertical, -1, yy)
    xx, yy = np.where(ao, bx, xx), np.where(ao, by, yy)
    return np.where(bo, ax, xx), np.where(bo, ay, yy)

def fermat(F, lo, hi, w, gap):
    den = F.sub(hi, lo)
    xx = F.div(F.mul((12 * gap) % F.p, w), den)
    yy = F.div(F.mul((36 * gap) % F.p, F.add(lo, hi)), den)
    xx, yy = np.where(den == 0, -1, xx), np.where(den == 0, -1, yy)
    nz = den != 0
    assert np.all(F.sub(F.mul(yy[nz], yy[nz]), F.mul(F.mul(xx[nz], xx[nz]), xx[nz])) == (-432 * gap ** 2) % F.p)
    return xx, yy

def old_roots(u, p):
    upper, lower = Fraction(u), Fraction(1)
    columns = []
    for step in range(5):
        if step % 2 == 0:
            columns.append([int(x.numerator % p * pow(x.denominator, -1, p) % p)
                            for x in (lower, upper)])
        if step != 4:
            a, b = upper ** 3, lower ** 3
            upper, lower = lower * (2 * a - b) / (a + b), upper * (2 * b - a) / (a + b)
    return columns

def columns(F, gaps):
    result = []
    jroots = F.roots[F.add(F.cubes, gaps[0])]
    kroots = F.roots[F.add(F.cubes, gaps[1])]
    for i in range(3):
        for j in range(3):
            good = (jroots[:, i] >= 0) & (kroots[:, j] >= 0)
            result.append(np.column_stack((F.elements[good], jroots[good, i], kroots[good, j], np.ones(sum(good), dtype=np.int64))))
    unity = F.roots[1]
    unity = unity[unity >= 0]
    result.append(np.array([(1, j, k, 0) for j in unity for k in unity], dtype=np.int64))
    data = np.concatenate(result)
    if F.degree > 1:
        first = F.frobenius(data[:, :3])
        def less(a, b):
            return (a[:, 0] < b[:, 0]) | ((a[:, 0] == b[:, 0]) & ((a[:, 1] < b[:, 1]) | ((a[:, 1] == b[:, 1]) & (a[:, 2] < b[:, 2]))))
        good = less(data[:, :3], first)
        if F.degree == 3:
            good &= less(data[:, :3], F.frobenius(first))
        data = data[good]
    return data

def images(F, data, gaps):
    columns_out = []
    for (i, j), gap in zip(AXES, gaps):
        point = fermat(F, data[:, i], data[:, j], data[:, 3], gap)
        trace, conjugate = point, point
        for _ in range(1, F.degree):
            conjugate = tuple(np.where(x < 0, -1, F.frobenius(np.maximum(x, 0))) for x in conjugate)
            trace = add_points(F, trace, conjugate)
        x, y = trace
        assert np.all(x < F.p) and np.all(y < F.p)
        columns_out.append(np.where(x < 0, 0, 1 + x * F.p + y))
    return np.column_stack(columns_out)

def curve_table(F, gap):
    p = F.p
    points = [(-1, -1)] + [(x, y) for x in range(p) for y in range(p)
                           if (y * y - x ** 3 + 432 * gap ** 2) % p == 0]
    codes = [0 if x < 0 else 1 + x * p + y for x, y in points]
    by_code = {c: i for i, c in enumerate(codes)}
    x, y = np.array(points, dtype=np.int64).T
    xx, yy = add_points(F, (x[:, None], y[:, None]), (x[None, :], y[None, :]))
    coded = np.where(xx < 0, 0, 1 + xx * p + yy)
    table = np.array([[by_code[int(v)] for v in row] for row in coded], dtype=np.int64)
    return codes, by_code, table

def multiply(table, index, n):
    if n < 0:
        index = int(np.where(table[index] == 0)[0][0])
        n = -n
    answer = 0
    while n:
        if n % 2:
            answer = int(table[answer, index])
        index = int(table[index, index])
        n //= 2
    return answer

def symbolic_labels(old, p):
    omega = next(a for a in range(2, p) if pow(a, 3, p) == 1)
    result = {}
    for row in range(3):
        for exponents in product(range(3), repeat=3):
            if row == 2 and exponents[0] != 0:
                continue
            coordinates = tuple(pow(omega, exponents[i], p) * (old[i][row] if row < 2 else 1) % p for i in range(3)) + (int(row < 2),)
            label = 27 * row + 9 * exponents[0] + 3 * exponents[1] + exponents[2]
            assert coordinates not in result
            result[coordinates] = (label, row, exponents)
    return result

def verify_symbolic(divisor, target, labels):
    points = [labels[tuple(point)] for point in divisor]
    for axis, (i, j) in enumerate(AXES):
        coeff = [0, 0, 0, 0]
        flex = 0
        for label, seed, exponents in points:
            a, b = exponents[i], exponents[j]
            flex += a - b
            if seed < 2:
                phase = (a + b) % 3
                coeff[2 * seed] += int(phase == 0) - int(phase == 2)
                coeff[2 * seed + 1] += int(phase == 1) - int(phase == 2)
        assert coeff == [target[1 + 2 * axis], 0, target[2 + 2 * axis], 0]
        assert flex % 3 == 0
    return [point[0] for point in points]

def audit_fiber(p, u, targets, fields):
    F = fields[1]
    old = old_roots(u, p)
    gaps = [(old[j][0] ** 3 - old[i][0] ** 3) % p for i, j in AXES]
    assert all(gaps) and all(x for row in old for x in row)
    tables = [curve_table(F, d) for d in gaps]
    traces, points_by_degree = [], {}
    for degree in (1, 2, 3):
        data = columns(fields[degree], gaps)
        points_by_degree[degree] = data
        codes = images(fields[degree], data, gaps)
        indices = np.array([[tables[i][1][int(row[i])] for i in range(3)] for row in codes], dtype=np.int64)
        traces.append(indices)
    target_indices = []
    olddata = np.array([[old[i][j] for i in range(3)] + [1] for j in range(2)], dtype=np.int64)
    oldcodes = images(F, olddata, gaps)
    for target in targets:
        value = []
        for i in range(3):
            table = tables[i][2]
            a = multiply(table, tables[i][1][int(oldcodes[0, i])], target[1 + 2 * i])
            b = multiply(table, tables[i][1][int(oldcodes[1, i])], target[2 + 2 * i])
            value.append(int(table[a, b]))
        target_indices.append(tuple(value))
    counts = {value: [0, 0, 0] for value in target_indices}
    for row in traces[2]:
        key = tuple(row)
        if key in counts:
            counts[key][0] += 1
    q1, q2 = traces[:2]
    for point in q1:
        mixed = np.column_stack([tables[i][2][point[i], q2[:, i]] for i in range(3)])
        for row in mixed:
            key = tuple(row)
            if key in counts:
                counts[key][1] += 1
    preimages = {value: [] for value in target_indices}
    for a, b, c in combinations_with_replacement(range(len(q1)), 3):
        key = tuple(int(tables[i][2][tables[i][2][q1[a, i], q1[b, i]], q1[c, i]]) for i in range(3))
        if key in counts:
            counts[key][2] += 1
            preimages[key].append([points_by_degree[1][j].tolist() for j in (a, b, c)])
    result, labels = [], symbolic_labels(old, p)
    for target, value in zip(targets, target_indices):
        actual = counts[value]
        expected = [0, 0, sum(target[-3:])]
        assert actual == expected, (p, u, target, actual, expected)
        symbolic = [verify_symbolic(divisor, target, labels) for divisor in preimages[value]]
        result.append({"trace_index": target[0], "p": p, "u": u,
                       "splitting_type_counts": actual, "old_section_labels": symbolic,
                       "rational_divisors": preimages[value]})
    return {"p": p, "u": u, "irreducible_point_counts": [len(x) for x in traces], "targets": result}

def main():
    rows = [list(map(int, line.split())) for line in (HERE.parent / "w14_cubic_trace/certificate.tsv").read_text().splitlines()[1:]]
    assert len(rows) == 43
    groups = {}
    for row in rows:
        groups.setdefault((row[7], row[8]), []).append(row)
    results = []
    for p in (43, 67):
        fields = {d: Field(p, d) for d in (1, 2, 3)}
        for field in fields.values():
            assert np.all(field.mul(field.elements[1:], field.inverse(field.elements[1:])) == 1)
        for (prime, u), targets in sorted(groups.items()):
            if prime != p:
                continue
            result = audit_fiber(p, u, targets, fields)
            results.append(result)
            print(json.dumps({"p": p, "u": u, "targets_checked": len(targets), "irreducible_point_counts": result["irreducible_point_counts"]}), flush=True)
    receipt = {"independent_selected_fibers": len(results), "trace_targets_checked": 43,
               "arithmetic": "explicit polynomial fields and Frobenius, numpy integer arrays",
               "all_counts_and_symbolic_labels_match": True, "fibers": results,
               "root_solved": False, "lean_checker_pass": False}
    HERE.joinpath("cubic_fiber_audit.json").write_text(json.dumps(receipt, indent=2) + "\n")

if __name__ == "__main__":
    main()
