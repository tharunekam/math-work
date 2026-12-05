"""Compile the exact sixth-row progression and inspect the dependencies of every new theorem."""
import argparse
import hashlib
import importlib.util
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = HERE.parent
DATA = "7dbb6052df1d944841fcd552619e7f5fb52246f7"
STATEMENT = "0272067ceb5dbe22f40398c65439db9d639994f3"
RUNNER = "6d9c818c5983591ffeb7790962875228b86971d1"
INPUTS = {
    "ResidualCertificate": "2f1304de2d68befd01213f4015289701c083ba09",
    "BoundedCount": "5ba1668f320c5ae41bb49189072d93c4c7db04b5",
    "WitnessLower": "0e70bc9c1d5ce91d690a6e91c7818dcbae5ca7e8",
}
LOCAL_NAMES = [
    "coprime_of_identity", "modulus_ne_zero", "residue_coprime", "residue_shift",
    "fib27", "catalan6", "positive_of_witness", "fixed_witness", "arbitrarily_large",
    "dominating_sequence", "least_index_of_bound",
]
NAMES = ["Nat.forall_exists_prime_gt_and_modEq", "HouZengCertificate.count_ge_witnesses"] + [
    f"W39SixthRow.{name}" for name in LOCAL_NAMES
]
MODS = ["OMAStatements/S_oeis_a154404", *INPUTS, "W39SixthRowNumbers", "W39SixthRow", "W39SixthRowAudit"]


def pinned(path, sha):
    data = path.read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != sha:
        raise ValueError(f"incorrect source blob {path}")
    return data


def numbers():
    original = pinned(RUN / "review/kernel-47449013231/artifact/W39FiveRowsData.lean", DATA).decode()
    lines = [re.findall(rf"^abbrev {key} : ℕ := ([0-9]+)$", original, re.M) for key in ("M", "R")]
    if any(len(values) != 1 for values in lines):
        raise ValueError("expected the unique modulus and residue declarations in the original Lean file")
    m, r = [int(values[0]) for values in lines]
    a = r - 196550
    x = pow(a, -1, m)
    y = (a * x - 1) // m
    if not (196550 < r < m and a * x == m * y + 1):
        raise ValueError("invalid Bezout certificate")
    return f"""import Mathlib

namespace W39SixthRow

abbrev M : ℕ := {m}
abbrev R : ℕ := {r}
abbrev A : ℕ := R - 196550

theorem coprime_of_identity {{a m x y : ℕ}} (e : a*x = m*y+1) : a.Coprime m := by
  apply Nat.eq_one_of_dvd_one
  have ha : Nat.gcd a m ∣ a*x := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) x
  have hm : Nat.gcd a m ∣ m*y := dvd_mul_of_dvd_left (Nat.gcd_dvd_right a m) y
  rw [e] at ha
  exact (Nat.dvd_add_iff_right hm).2 ha

theorem modulus_ne_zero : M ≠ 0 := by decide
theorem residue_coprime : A.Coprime M :=
  coprime_of_identity (x := {x}) (y := {y}) (by decide)
theorem residue_shift : (A+196550) % M = R := by decide

end W39SixthRow
"""


def prepare(out):
    # Compile the frozen upstream module byte-for-byte, including its pre-existing open conjecture.
    # Every new declaration below must pass the independent kernel axiom audit.
    path = out / (MODS[0] + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(pinned(RUN / "lean/registered-statement.lean", STATEMENT))
    for name, sha in INPUTS.items():
        (out / (name + ".lean")).write_bytes(pinned(RUN / f"lean/{name}.lean", sha))
    (out / "W39SixthRowNumbers.lean").write_text(numbers())
    (out / "W39SixthRow.lean").write_bytes((HERE / "W39SixthRow.lean").read_bytes())
    (out / "W39SixthRowAudit.lean").write_text(
        "import W39SixthRow\n\n" + "".join("#print axioms " + name + "\n" for name in NAMES)
    )
    for name in MODS[1:]:
        source = (out / (name + ".lean")).read_text()
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|of_decide_eq_true_trustReduction)\b", source):
            raise ValueError("unexpected source token in " + name)


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    out = args.results.resolve()
    out.mkdir(parents=True, exist_ok=True)
    helper = RUN / "two-row/check.py"
    pinned(helper, RUNNER)
    spec = importlib.util.spec_from_file_location("original_lean_runner", helper)
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    prepare(out)
    compiler, version, env = runner.checked_environment(args.formal.resolve(), out)
    for name in MODS:
        runner.run_module(name, compiler, env, out, name == "W39SixthRowAudit")
    log = (out / "W39SixthRowAudit.log").read_text()
    axioms = {}
    for name in NAMES:
        pattern = r"^'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
        matches = re.findall(pattern, log, re.M)
        if len(matches) != 1:
            raise ValueError(f"missing or duplicate axiom report for {name}")
        values = sorted(v.strip() for v in matches[0].split(",") if v.strip())
        if not set(values) <= runner.ALLOWED:
            raise ValueError(f"unapproved axioms for {name}: {values}")
        axioms[name] = values
    cmds = [json.loads(l) for l in (out / "commands.jsonl").read_text().splitlines()]
    if [c["module"] for c in cmds] != MODS or any(c["exit"] != 0 for c in cmds):
        raise ValueError("kernel command trace does not match")
    result = {
        "status": "kernel_checked", "toolchain": version, "formal_commit": runner.FORMAL,
        "mathlib_commit": runner.MATHLIB, "original_registered_statement": STATEMENT,
        "checked_definition_only": True, "original_five_row_data": DATA, "fibonacci_index": 27,
        "catalan_index": 6, "fibonacci_value": 196418, "catalan_value": 132,
        "scope": "arbitrarily large represented targets in the original five-row odd progression",
        "root_established": False, "official_checked": False, "commands": cmds, "axioms": axioms,
    }
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
