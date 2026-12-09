"""Rebuild the pinned native coloring construction and check its registered conclusion."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = Path("formal").resolve()
RESULT = Path("result").resolve()
RESULT.mkdir(exist_ok=True)
if "W842_NATIVE_LEAN" in os.environ:
    os.environ["PATH"] = str(Path(os.environ["W842_NATIVE_LEAN"]).parent) + os.pathsep + os.environ["PATH"]
    os.environ["LEAN_PATH"] = os.environ["W842_LEAN_PATH"]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def check(command, entry):
    result = subprocess.run(command, cwd=PROJECT, text=True, encoding="utf-8", capture_output=True, timeout=1100)
    entry.update(command=command, exit_status=result.returncode, stdout=result.stdout, stderr=result.stderr)
    print("+", *command, flush=True)
    print(result.stdout, end="", flush=True)
    print(result.stderr, end="", flush=True)
    (RESULT / "replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if result.returncode or result.stderr or "warning:" in result.stdout:
        raise RuntimeError(entry["command"])

sources = json.loads((HERE / "native-sources.json").read_text())
receipt = dict(worker_commit=os.environ["GITHUB_SHA"], canonical=os.environ["CANONICAL"],
               formal=os.environ["FORMAL"], mathlib=os.environ["MATHLIB"], modules=[])
# Resolve sources by their original Git blob even when the same verified file
# moved inside the later geometry snapshot. No source is downloaded per module.
root = Path.cwd().resolve()
source_dirs = {
    "evidence": (HERE, os.environ["GITHUB_SHA"]),
    "geometry": (root/"geometry"/"research/math-fleet/workers/w842/paired/affine-grid/lean", os.environ["GEOMETRY"]),
    "arithmetic": (root/"arithmetic"/"research/math-fleet/workers/w842/support/affine-kernel-20261208/lean", os.environ["ARITHMETIC"]),
}
wanted = {(s["module"], s["blob"]) for s in sources}
checkouts = {}
for checkout, (directory, revision) in source_dirs.items():
    actual = subprocess.check_output(["git", "-C", str(root/checkout), "rev-parse", "HEAD"], text=True).strip()
    assert actual == revision, (checkout, revision, actual)
    for candidate in sorted(directory.rglob("*.lean")):
        key = (candidate.stem, git_blob(candidate.read_bytes()))
        if key in wanted:
            checkouts[key] = (candidate, checkout, revision)
assert set(checkouts) == wanted, sorted(wanted - set(checkouts))
for spec in sources:
    name, rev, path = spec["module"], spec["revision"], spec["path"]
    candidate, checkout, revision = checkouts[(name, spec["blob"])]
    data = candidate.read_bytes()
    assert git_blob(data) == spec["blob"], (rev, path, git_blob(data))
    assert not re.search(rb"\b(?:sorry|admit|axiom|implemented_by|unsafe|native_decide)\b", data), path
    (PROJECT / (name + ".lean")).write_bytes(data)
    entry = dict(spec, sha256=digest(data), checkout=checkout, checkout_revision=revision,
                 checkout_path=candidate.relative_to(root/checkout).as_posix())
    receipt["modules"].append(entry)
    if "W842_NATIVE_LEAN" in os.environ:
        lean = Path(os.environ["W842_NATIVE_LEAN"])
        command = [str(lean), "-j2", "--root=.", "-o", name+".olean", name+".lean"]
    else:
        command = ["lake", "env", "bash", "-c", 'export LEAN_PATH=".:$LEAN_PATH"; exec lean -o "$1.olean" "$1.lean"', "_", name]
    check(command, entry)
    axiom_lists = re.findall(r"depends on axioms: \[([^\]]*)\]", entry["stdout"])
    for axioms in axiom_lists:
        assert set(part.strip() for part in axioms.split(",")) <= {"propext","Classical.choice","Quot.sound"}, (name, axioms)
    if name == "AuditIntegration":
        assert len(axiom_lists) == 4, entry
    if name == "RegisteredNative":
        assert len(axiom_lists) == 3, entry
        for theorem in ("not_P_of_avoiding", "registered_gap_family", "registered_gap405000000"):
            assert f"'Erickson.EnumeratedPalette.{theorem}' depends on axioms:" in entry["stdout"], theorem
    if name == "RegisteredRepairs":
        expected = {"registered_four_bands_780971", "registered_rectangle_780972"}
        assert len(axiom_lists) == len(expected), entry
        for theorem in expected:
            assert f"'Erickson.EnumeratedPalette.{theorem}' depends on axioms:" in entry["stdout"], theorem
    if name == "RegisteredPrimeProducts":
        expected = {"primeRow_max_divisor", "registered_prime_products_1350697", "registered_prime_family_1350697"}
        for theorem in expected:
            assert (f"'Erickson.EnumeratedPalette.{theorem}' depends on axioms:" in entry["stdout"]
                    or f"'Erickson.EnumeratedPalette.{theorem}' does not depend on any axioms" in entry["stdout"]), theorem
        assert len(axiom_lists) + entry["stdout"].count("does not depend on any axioms") == 3
    entry["olean_sha256"] = digest((PROJECT / (name + ".olean")).read_bytes())
# A separate fresh import of the just-built module, with the same axiom checks.
audit_source = "import RegisteredPrimeProducts\n" + "".join(
    "#print axioms Erickson.EnumeratedPalette." + n + "\n"
    for n in ("primeRow_max_divisor", "registered_prime_products_1350697", "registered_prime_family_1350697"))
(PROJECT / "FreshPrimeProducts.lean").write_bytes(audit_source.encode())
audit_entry = dict(module="FreshPrimeProducts", sha256=digest(audit_source.encode()))
receipt["fresh_import"] = audit_entry
lean = Path(os.environ["W842_NATIVE_LEAN"])
check([str(lean), "-j2", "--root=.", "FreshPrimeProducts.lean"], audit_entry)
# Normalize only report whitespace, not theorem names or axiom tokens.
def normalized_reports(stdout):
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout)
    pairs = [(theorem, tuple(sorted(part.strip() for part in axioms.split(","))))
             for theorem, axioms in reports]
    pairs += [(theorem, ()) for theorem in re.findall(
        r"'([^']+)' does not depend on any axioms", stdout)]
    assert len(pairs) == len(dict(pairs)), pairs
    assert all(set(tokens) <= {"propext", "Classical.choice", "Quot.sound"}
               for _, tokens in pairs), pairs
    return dict(pairs)

expected_reports = {"Erickson.EnumeratedPalette." + n for n in
    ("primeRow_max_divisor", "registered_prime_products_1350697", "registered_prime_family_1350697")}
built_reports = normalized_reports(receipt["modules"][-1]["stdout"])
fresh_reports = normalized_reports(audit_entry["stdout"])
assert set(built_reports) == set(fresh_reports) == expected_reports
assert fresh_reports == built_reports, audit_entry
audit_entry["normalized_axiom_reports"] = fresh_reports
receipt["passed"] = True
(RESULT / "replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
print("W842_REPLAY_JSON=" + json.dumps(receipt, separators=(",", ":")), flush=True)
