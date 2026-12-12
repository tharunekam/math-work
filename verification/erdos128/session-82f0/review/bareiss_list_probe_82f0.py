"""A shrinking-list arithmetic implementation checked against the same oracle.

Session sess-20261211-2255-82f0. The original 92-by-92 integer input and all
91 expected weights come from the already authenticated leaf28 probe. This
algorithm removes the selected row and first column at each step, avoiding
array-indexed update maps. Every division and final Fraction is checked.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import reduce
from math import gcd
import hashlib
import json
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE_SHA = "fc880830aa2cea58ab3fe7cad49c75fb135a22469c0fdc180da9b23a38bc2ede"
ORACLE_SHA = "859fcc4e63fdacc18baf43fe4718ce042868482b1a00feba14ddbfa22a6d39f1"


def main():
    source = ROOT / "lemmas/E128Session82f0/Compact/ReconstructListArithmetic.lean"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA
    oracle_raw = (HERE / "bareiss-probe-leaf-28.json").read_bytes()
    assert hashlib.sha256(oracle_raw).hexdigest() == ORACLE_SHA
    oracle = json.loads(oracle_raw)
    matrix = oracle["matrix"]
    count = oracle["variables"]
    rows = [r[:] for r in matrix]
    upper = []
    previous, updates, digits = 1, 0, 1
    tick = time.perf_counter()
    for _ in range(count):
        i = next(i for i, row in enumerate(rows) if row[0])
        pivot = rows.pop(i)
        upper.append(pivot)
        next_rows = []
        for row in rows:
            converted = []
            for value, top in zip(row[1:], pivot[1:]):
                numerator = pivot[0] * value - row[0] * top
                assert numerator % previous == 0
                converted.append(numerator // previous)
                updates += 1
                digits = max(digits, len(str(abs(converted[-1]))))
            next_rows.append(converted)
        rows = next_rows
        previous = pivot[0]
    den = abs(upper[-1][0])
    assert den > 0
    values = []
    for row in reversed(upper):
        right = den * row[-1] - sum(x * y for x, y in zip(row[1:], values))
        assert row[0] != 0 and right % row[0] == 0
        value = right // row[0]
        assert value >= 0
        values = [value] + values
    common = reduce(gcd, values, den)
    den, values = den // common, [x // common for x in values]
    assert den == int(oracle["denominator"])
    assert values == list(map(int, oracle["numerators"]))
    elapsed = time.perf_counter() - tick

    def literal(n):
        return f"({n})" if n < 0 else str(n)

    matrix_text = "[" + ",\n  ".join("[" + ",".join(map(literal, row)) + "]" for row in matrix) + "]"
    weights_text = "[" + ",".join(map(str, values)) + "]"
    text = f'''import E128Session82f0.Compact.ReconstructListArithmetic

/- Session sess-20261211-2255-82f0. Same exact leaf28 workload as the array
probe, now using shrinking list matrices. Arithmetic equality only. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace E128Session82f0.Compact.ListArithmetic

def probeMatrix : Matrix := {matrix_text}
def probeDen : ℕ := {den}
def probeNums : List ℕ := {weights_text}

theorem original_leaf_28_weights :
    solve {count} probeMatrix = some (probeDen, probeNums) := by
  decide +kernel

end E128Session82f0.Compact.ListArithmetic
'''
    probe = ROOT / "lemmas/E128Session82f0/Compact/ReconstructListProbe.lean"
    probe.write_text(text)
    result = {"kind": "SHRINKING_LIST_BAREISS_SAME_ORACLE_PROBE", "session_id": "sess-20261211-2255-82f0",
              "arithmetic_source_sha256": SOURCE_SHA, "oracle_report_sha256": ORACLE_SHA,
              "matrix_sha256": oracle["matrix_sha256"], "all_input_and_expected_values_identical": True,
              "every_division_exact": True, "all_expected_fractions_recovered": True,
              "elimination_updates": updates, "max_intermediate_digits": digits,
              "python_seconds": elapsed, "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "lean_probe_path": str(probe), "lean_probe_sha256": hashlib.sha256(probe.read_bytes()).hexdigest(),
              "lean_probe_bytes": len(probe.read_bytes()), "lean_acceptance": False,
              "kernel_performance_not_yet_measured": True}
    out = HERE / "bareiss-list-probe.json"
    out.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    files = [source, probe, Path(__file__), out]
    manifest = {"session_id": "sess-20261211-2255-82f0", "scope": "same_leaf28_arithmetic_comparison_only",
                "files": [{"path": str(p.relative_to(ROOT)), "bytes": len(p.read_bytes()),
                           "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files],
                "no_real_or_full_domain_conclusion": True}
    staging = HERE / "bareiss-list-probe-staging.json"
    staging.write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(json.dumps({**result, "staging_path": str(staging), "staging_sha256": hashlib.sha256(staging.read_bytes()).hexdigest()}), flush=True)


if __name__ == "__main__":
    main()
