"""Generate row-wise, kernel-reducible certificate checks from a saved search certificate."""

import argparse
from math import comb
from pathlib import Path
import json


def build(certificate):
    data = json.loads(certificate.read_text())
    n = data["n"]
    factors = dict(data["offset_certificate"])
    if len(factors) != len(data["offset_certificate"]):
        raise ValueError("duplicate offset")
    fibs = [0, 1]
    while fibs[-1] <= n:
        fibs.append(fibs[-1] + fibs[-2])
    cats = []
    while not cats or cats[-1] <= n:
        t = len(cats)
        cats.append(comb(2 * t, t) // (t + 1))
    S, T = len(fibs) - 1, len(cats) - 1
    rows, exceptions, used = [], [], set()
    for s, fs in enumerate(fibs[:S]):
        row = []
        for t, ct in enumerate(cats[:T]):
            d = 0
            b = fs + ct
            if s >= 2 and t >= 1 and n - b >= 3:
                datum = factors[b]
                used.add(b)
                if datum == "prime":
                    exceptions.append((s, t))
                else:
                    d = datum
                    if not (2 <= d < n - b and (n - b) % d == 0):
                        raise ValueError((s, t, d))
            row.append(d)
        rows.append(row)
    if used != set(factors):
        raise ValueError("unused or missing certificate offsets")
    e = "[" + ", ".join(f"({s}, {t})" for s, t in exceptions) + "]"
    lines = ["import BoundedCount", "", "namespace HouZengRegression", "",
             "open HouZengCertificate OMA.S_oeis_a154404", "",
             "set_option maxRecDepth 32768", "set_option maxHeartbeats 4000000", "",
             f"private def exceptions : List (ℕ × ℕ) := {e}", ""]
    for s in range(2, S):
        row = str(rows[s])
        lines.extend([f"private def row{s} : List ℕ := {row}",
                      f"private theorem valid{s} : tableRowOK {n} {T} {s} exceptions row{s} = true := by decide", ""])
    lines.extend([f"theorem count_le : a {n} ≤ {len(exceptions)} := by",
                  f"  have hF : {n} < Nat.fib {S} := by rw [← Nat.fastFib_eq]; decide",
                  f"  have hC : {n} < catalan {T} := by rw [← catalanValue_eq]; decide",
                  "  have hsize : exceptions.toFinset.card ≤ " + str(len(exceptions)) + " := by decide",
                  f"  refine (a_le_exception_card {n} {S} {T} exceptions.toFinset hF hC ?_).trans hsize",
                  "  intro s hs hS t ht hT", "  interval_cases s"])
    for s in range(2, S):
        lines.append(f"  · exact row_covers {n} {T} {s} exceptions row{s} valid{s} (by decide) t ht hT")
    lines.extend(["", "end HouZengRegression", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(build(args.certificate))
