"""Rebuild a finite witness from its parameters, check both Sidon criteria, and verify its caps."""

import argparse
import hashlib
import json
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(horizon, dest, parameters, supplied_marks):
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for name in ["replay", "verify"]:
            subprocess.run(["g++", "-O3", "-std=c++17", str(HERE / f"{name}.cpp"),
                            "-o", str(work / name)], check=True)
        reconstructed = subprocess.check_output([work / "replay", parameters])
        marks = list(map(int, reconstructed.split()))
        if len(marks) != (1 << horizon) + 1 or marks != sorted(set(marks)):
            raise ValueError("Incorrect length or unsorted witness")
        if supplied_marks and marks != list(map(int, supplied_marks.read_text().split())):
            raise ValueError("Modular reconstruction differs from search witness")
        raw = work / "marks.txt"
        raw.write_bytes(reconstructed)
        verified = subprocess.check_output([work / "verify", raw], text=True)
        rows = []
        for k in range(horizon + 1):
            denominator = (k + 1) * 4**k
            value = marks[1 << k]
            rows.append((Fraction(value, denominator), k, value, denominator))
        optimum = max(row[0] for row in rows)
        packet = {"coefficient_numerator": optimum.numerator,
                  "coefficient_denominator": optimum.denominator,
                  "horizon": horizon, "marks": marks}
        out = dest / f"H{horizon}.json"
        encoded = (json.dumps(packet, separators=(",", ":")) + "\n").encode()
        if supplied_marks:
            out.write_bytes(encoded)
        elif out.read_bytes() != encoded:
            raise ValueError(f"Reconstruction differs from canonical packet {out}")
        report = {
            "horizon": horizon, "coefficient_numerator": optimum.numerator,
            "coefficient_denominator": optimum.denominator,
            "attained_at": [row[1] for row in rows if row[0] == optimum],
            "number_of_marks": len(marks), "last_mark": marks[-1],
            "independent_enumeration": dict(line.split("=") for line in verified.splitlines()),
            "sha256": {f"H{horizon}.json": sha(out), parameters.name: sha(parameters),
                       **{f"{name}.cpp": sha(HERE / f"{name}.cpp") for name in ["replay", "verify"]}},
            "dyadic": [{"level": k, "rank": 1 << k, "mark": value,
                        "denominator": denominator, "floor_cap": int(optimum * denominator)}
                       for _, k, value, denominator in rows],
        }
        expected = {key: int(n) for key, n in report["independent_enumeration"].items()}
        if expected != {"positive_differences": len(marks)*(len(marks)-1)//2,
                        "sums_including_doubles": len(marks)*(len(marks)+1)//2}:
            raise ValueError("Incomplete independent enumeration")
        receipt = json.dumps(report, indent=2) + "\n"
        reportfile = dest / f"H{horizon}-checks.json"
        if supplied_marks:
            reportfile.write_text(receipt)
        elif reportfile.read_text() != receipt:
            raise ValueError("The reconstructed verification receipt differs")
        print(f"H{horizon}: {optimum}, {len(marks)} marks, {sha(out)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("horizon", type=int, choices=[11,12])
    parser.add_argument("--directory", type=Path, default=HERE)
    parser.add_argument("--write-from", type=Path,
                        help="Write packet and receipt after checking this independent list of marks")
    args = parser.parse_args()
    folder = args.directory.resolve()
    run(args.horizon, folder, folder / f"H{args.horizon}.params", args.write_from)
