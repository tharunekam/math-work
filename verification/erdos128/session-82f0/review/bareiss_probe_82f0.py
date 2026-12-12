"""Independent exact-value probe for the pure Lean integer reconstruction.

Builds the already checked canonical leaf28 zero-face equations and compares
fraction-free elimination/back substitution against all original Fraction
weights. Emits a standalone Lean arithmetic workload; no real inequality or
full donor claim follows before its later CheckLeaf application.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd, lcm
from functools import reduce
import hashlib
import json
import time

import compress_common_grid as C

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
ROOT = OWNED.parents[2]
PACKET_SHA = "41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943"
SOURCE_SHA = "f0972f8eea8474126743c0ee2123b5d85e2d662e0260ea1639c38da8db325486"


def canonical(x):
    return json.dumps(x, separators=(",", ":")).encode()


def solve(matrix, n):
    a = [row[:] for row in matrix]
    previous, operations, digits = 1, 0, 1
    for k in range(n):
        pivot_index = next(i for i in range(k, len(a)) if a[i][k])
        a[k], a[pivot_index] = a[pivot_index], a[k]
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            left = a[i][k]
            for j in range(k + 1, n + 1):
                numerator = pivot * a[i][j] - left * a[k][j]
                assert numerator % previous == 0, "Reject a nonexact elimination division"
                a[i][j] = numerator // previous
                digits = max(digits, len(str(abs(a[i][j]))))
                operations += 1
            a[i][:k+1] = [0] * (k + 1)
        previous = pivot
    den = abs(a[n-1][n-1])
    assert den > 0
    values = [0] * n
    for i in range(n - 1, -1, -1):
        right = den * a[i][n] - sum(a[i][j] * values[j] for j in range(i + 1, n))
        assert a[i][i] and right % a[i][i] == 0
        values[i] = right // a[i][i]
        assert values[i] >= 0
    common = reduce(gcd, values, den)
    return den // common, [x // common for x in values], operations, digits


def main():
    start = time.perf_counter()
    packet_raw = (OWNED / "search/full-2-5/full-2-5-compressed.json").read_bytes()
    assert hashlib.sha256(packet_raw).hexdigest() == PACKET_SHA
    source = ROOT / "lemmas/E128Session82f0/Compact/ReconstructArithmetic.lean"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    G = C.G
    base = [(tuple(-x for x in G.bits(mask)), -F(2, 5)) for mask in G.MAXIMAL]
    base.append((tuple(int(v in G.HEAVY) for v in G.LABELS), F(1, 2)))
    leaves = []

    def walk(node, rows):
        if node[0] == "b":
            _, a, b, ge, le = node
            walk(ge, rows + [(tuple(a), F(b))])
            walk(le, rows + [(tuple(-x for x in a), -F(b))])
        else:
            leaves.append((node, rows))

    walk(json.loads(packet_raw)["tree"], base)
    node, rows = leaves[28]
    terms, halves, squares = node[1]
    normals = G.EYE + tuple(tuple(F(x) - b for x in a) for a, b in rows)
    columns = [C.product(normals[i], normals[j]) for i, j, _ in terms]
    columns += [C.product(tuple(map(F, a)), tuple(map(F, a))) for a, _ in squares]
    columns += [C.energy(h[0], h[1]) for h in halves]
    values = [F(t[2]) for t in terms] + [F(s[1]) for s in squares] + [F(h[2]) for h in halves]
    target = tuple(x / 25 for x in C.product(G.ONE, G.ONE))
    residual = [t - sum(v * col[k] for v, col in zip(values, columns)) for k, t in enumerate(target)]
    assert all(x == 0 for x in residual)
    n = len(values)
    matrix = []
    for k, t in enumerate(target):
        row = [col[k] for col in columns] + [t]
        d = lcm(*(x.denominator for x in row))
        integer_row = [int(x * d) for x in row]
        common = reduce(gcd, integer_row)
        assert common > 0
        matrix.append([x // common for x in integer_row])
    matrix.append([int(i >= len(terms) + len(squares)) for i in range(n)] + [1])
    tick = time.perf_counter()
    den, nums, operations, digits = solve(matrix, n)
    mirror_seconds = time.perf_counter() - tick
    assert [F(x, den) for x in nums] == values
    expected_den = lcm(*(v.denominator for v in values))
    assert den == expected_den

    def integer(q):
        return f"({q})" if q < 0 else str(q)

    matrix_text = "#[" + ",\n  ".join("#[" + ",".join(map(integer, row)) + "]" for row in matrix) + "]"
    nums_text = "#[" + ",".join(map(str, nums)) + "]"
    lean = f'''import E128Session82f0.Compact.ReconstructArithmetic

/- Session sess-20261211-2255-82f0. Arithmetic performance/accuracy probe
only. Inputs are hash-bound to original canonical leaf28 at alpha2/5.
This is not a full-domain or real-weight theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace E128Session82f0.Compact

def probeMatrix : IntegerMatrix := {matrix_text}
def probeDen : ℕ := {den}
def probeNums : Array ℕ := {nums_text}

theorem original_leaf_28_weights :
    solveIntegerWeights {n} probeMatrix = some (probeDen, probeNums) := by
  decide +kernel

end E128Session82f0.Compact
'''
    output = ROOT / "lemmas/E128Session82f0/Compact/ReconstructProbe.lean"
    output.write_text(lean)
    report = {"kind": "BAREISS_EXACT_ORIGINAL_LEAF28_VALUE_PROBE", "session_id": "sess-20261211-2255-82f0",
              "packet_sha256": PACKET_SHA, "original_leaf_sha256": hashlib.sha256(canonical(node)).hexdigest(),
              "arithmetic_source_sha256": SOURCE_SHA, "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "lean_probe_path": str(output), "lean_probe_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
              "lean_probe_bytes": len(output.read_bytes()), "matrix": matrix, "matrix_sha256": hashlib.sha256(canonical(matrix)).hexdigest(),
              "variables": n, "rows": len(matrix), "denominator": str(den), "numerators": list(map(str, nums)),
              "every_weight_equals_original": True, "every_elimination_and_backsolve_division_exact": True,
              "elimination_updates": operations, "max_intermediate_decimal_digits": digits,
              "python_mirror_seconds": mirror_seconds, "elapsed_seconds": time.perf_counter() - start,
              "lean_acceptance": False, "kernel_runtime_tested": False}
    report_path = HERE / "bareiss-probe-leaf-28.json"
    report_path.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("matrix", "numerators")}), flush=True)


if __name__ == "__main__":
    main()
