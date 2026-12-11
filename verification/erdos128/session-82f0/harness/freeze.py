#!/usr/bin/env python3
"""Freeze one committed alpha milestone and an independent literal theorem type."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, write_json

HERE = Path(__file__).resolve().parent
PREFIX = "verification/erdos128/session-82f0/"
ORIGINAL = [
    ("Interpolation", PREFIX + "inputs/inputs/Interpolation.lean"),
    ("W160Mask", PREFIX + "inputs/inputs/W160Mask.lean"),
    ("SupportLift", PREFIX + "inputs/inputs/SupportLift.lean"),
    ("VegaDonors", PREFIX + "inputs/VegaDonors.lean"),
]


def git(repo, *args):
    proc = subprocess.run(["git", *args], cwd=repo, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode:
        raise RuntimeError(proc.stderr.decode(errors="replace"))
    return proc.stdout


def bytes_binding(data):
    import hashlib
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repository", required=True)
    p.add_argument("--source-commit", required=True)
    p.add_argument("--alpha", required=True)
    p.add_argument("--certificate", required=True, help="Exact committed certificate path")
    p.add_argument("--output", required=True)
    args = p.parse_args()
    repo, output = Path(args.repository).resolve(), Path(args.output).resolve()
    if output.exists():
        raise ValueError("Refuse to overwrite a frozen request")
    if not re.fullmatch(r"[0-9a-f]{40}", args.source_commit):
        raise ValueError("An immutable 40-hex source commit is required")
    alpha = Fraction(args.alpha)
    if not Fraction(71, 200) < alpha <= Fraction(2, 5):
        raise ValueError("Alpha is outside the exact claimed interval")
    if git(repo, "rev-parse", args.source_commit + "^{commit}").decode().strip() != args.source_commit:
        raise ValueError("Source commit mismatch")
    files = git(repo, "ls-tree", "-r", "--name-only", args.source_commit,
                "lemmas/E128Session82f0").decode().splitlines()
    cells = sorted(x for x in files if re.fullmatch(r"lemmas/E128Session82f0/D1Cell[0-9]{3}\.lean", x))
    if not cells:
        raise ValueError("No committed certificate cells")
    pairs = ORIGINAL + [
        ("E128Session82f0.D1Definitions", "lemmas/E128Session82f0/D1Definitions.lean")
    ] + [(Path(x).with_suffix("").as_posix().replace("lemmas/", "").replace("/", "."), x)
         for x in cells] + [
        ("E128Session82f0.D1Certificate", "lemmas/E128Session82f0/D1Certificate.lean"),
        ("E128Session82f0.D1Bind", "lemmas/E128Session82f0/D1Bind.lean"),
    ]
    modules = [{"module": module, "path": path,
                **bytes_binding(git(repo, "show", args.source_commit + ":" + path))}
               for module, path in pairs]
    certificate = {"path": args.certificate,
                   **bytes_binding(git(repo, "show", args.source_commit + ":" + args.certificate))}
    # The independent predicate is written out. It does not refer to the generated
    # independentBound, alternateHeavyDomain or alpha definitions.
    contract = f"""import E128Session82f0.D1Bind

/- Exact conditional donor support contract; not the full Erdős 128 statement. -/
namespace E128Expected82f0
open W9061604VegaDonors
open scoped BigOperators

theorem exact_type :
    SparseOn true (fun w =>
      ImageRegion (3 : Fin 4) w ∧
      ∀ a : X → Bool,
        (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
        (∑ i, if a i then w i else 0) ≤ ({alpha.numerator} / {alpha.denominator} : ℝ)) := by
  exact E128Session82f0.alternateHeavySparse

end E128Expected82f0
"""
    request = {
        "schema_version": 1, "kind": "E128_DONOR_SUPPORT",
        "scope": "Original mask24574 alternate-heavy ImageRegion3 conditional SparseOn theorem",
        "alpha": str(alpha), "source_commit": args.source_commit,
        "source_tree": git(repo, "rev-parse", args.source_commit + "^{tree}").decode().strip(),
        "pins": binding(HERE / "pins.json"), "modules": modules, "data": [certificate],
        "contract": {"module": "E128Expected82f0", "content": contract,
                     **bytes_binding(contract.encode())},
        "theorems": ["E128Session82f0.cell" + Path(x).stem.removeprefix("D1Cell") for x in cells] +
                    ["E128Session82f0.certified_sparse", "E128Session82f0.alternateHeavySparse"],
        "compile_timeout_seconds": 1800, "kernel_timeout_seconds": 1800,
        "registered_stock_verdict": None,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    write_json(output, request)
    output.with_suffix(".expected.lean").write_bytes(contract.encode())
    print(json.dumps({"request": str(output), "binding": binding(output),
                      "source_commit": args.source_commit, "alpha": str(alpha),
                      "modules": len(modules), "certificate": certificate}, indent=2))


if __name__ == "__main__":
    main()
