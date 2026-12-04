"""Exact two-coordinate lattice certificates for five-term product ratios 4, 6 and 12."""
import argparse
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
common = HERE.parent / "ratio2-arch-lll/lattice.py"
spec = importlib.util.spec_from_file_location("coefficient_two_lattice", common)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
determinant = module.determinant

def vectors(path, bits, count):
    data = json.loads(path.read_text())
    den = 10 ** data["denominator_power_of_ten"]
    scale = 1 << bits
    logs = data["two_point_logs_rows"]
    periods = data["real_period_columns"]
    assert len(logs) == count - 2 and len(periods) == 2 and all(len(row) == 2 for row in periods)
    rows = logs + list(zip(*periods))
    out = []
    for i, row in enumerate(rows):
        assert len(row) == 2
        entries = []
        for l, h in row:
            lo, hi = int(l), int(h)
            assert 0 <= hi - lo <= 2
            v = (scale * (lo + hi) + den) // (2 * den)
            assert max(abs(lo * scale - v * den), abs(hi * scale - v * den)) <= den
            entries.append(v)
        out.append([int(i == j) for j in range(count)] + entries)
    return out

def discover(rows, binary):
    # PARI operates on the transpose of our stored row basis.
    mat = "[" + ";".join(",".join(map(str, row)) for row in zip(*rows)) + "]"
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "basis.gp"
        source.write_text(f"B={mat}; T=qflll(B); print(vector({len(rows)},i,Vec(T[,i])));\n")
        output = subprocess.run([binary, "-fq", "-s", "500M", str(source)],
                                capture_output=True, text=True, check=True)
        if output.stderr:
            raise RuntimeError(output.stderr)
    return json.loads(output.stdout)

def bound(rows, transform):
    count = len(rows)
    assert len(transform) == count and all(len(z) == count for z in transform)
    assert abs(determinant(transform)) == 1
    basis = [[sum(x * y for x, y in zip(u, col)) for col in zip(*rows)] for u in transform]
    gram = [[sum(x * y for x, y in zip(u, v)) for v in basis] for u in basis]
    dets = [1] + [determinant([row[:n] for row in gram[:n]]) for n in range(1, count + 1)]
    assert all(d > 0 for d in dets)
    return isqrt(min(u // v for u, v in zip(dets[1:], dets)))

def main():
    p = argparse.ArgumentParser()
    p.add_argument("periods", type=Path)
    p.add_argument("--ratio", type=int, choices=(4, 6, 12), required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--bound-digits", type=int, required=True)
    p.add_argument("--transform", type=Path, required=True)
    p.add_argument("--gp")
    a = p.parse_args()
    count = 8 if a.ratio == 4 else 9
    rows = vectors(a.periods, a.bits, count)
    if a.gp:
        transform = discover(rows, a.gp)
        a.transform.write_text(json.dumps(transform, separators=(",", ":")) + "\n")
    lower = bound(rows, json.loads(a.transform.read_text()))
    B = 10 ** a.bound_digits
    # If x^2 >= 56Q/B, every vertical entry has magnitude at most (count+1)B.
    norm_squared = count + 2 * (count + 1) ** 2
    assert lower**2 > norm_squared * B**2
    xup = isqrt((56 * (1 << a.bits) + B - 1) // B) + 1
    result = {"periods_sha256":hashlib.sha256(a.periods.read_bytes()).hexdigest(),
              "transform_sha256":hashlib.sha256(a.transform.read_bytes()).hexdigest(),
              "real_coordinates":2, "coefficients":count, "ratio":a.ratio, "scale_bits":a.bits,
              "coefficient_abs_bound_digits":a.bound_digits, "norm_lower_power_two":lower.bit_length()-1,
              "strict_center_upper_power_ten":len(str(xup))}
    print(json.dumps(result, indent=2))
if __name__ == "__main__":
    main()
