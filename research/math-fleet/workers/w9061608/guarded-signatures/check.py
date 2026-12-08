"""Rebuild the two graph-checker variants and verify physical witnesses and pure Lean equations."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

area = Path(__file__).resolve().parent
work = area.parent
root = Path.cwd()
result = root / "results"
result.mkdir(exist_ok=True)


def digest(data):
    return sha256(data).hexdigest()


def assemble():
    data = (work / "domain-width/Repaired.lean").read_bytes()
    if digest(data) != "a611ea504218a46a567f85a8d2a6f29fe734c62b05131705c4eba771b66fb141":
        raise ValueError("unexpected repaired graph proof")
    source = data.decode()
    edits = json.loads((area / "edits.json").read_text(encoding="utf-8"))
    for label, changes, expected in edits:
        for old, new in changes:
            if source.count(old) != 1:
                raise ValueError("non-unique edit in " + label)
            source = source.replace(old, new)
        encoded = source.encode()
        if digest(encoded) != expected or len(encoded) > 524288:
            raise ValueError("unexpected output " + label)
        (result / (label + ".lean")).write_bytes(encoded)


def run_record(args, name, **kwargs):
    proc = subprocess.run(args, capture_output=True, **kwargs)
    (result / (name + ".stdout")).write_bytes(proc.stdout)
    (result / (name + ".stderr")).write_bytes(proc.stderr)
    record = {"command": list(map(str, args)), "exit_code": proc.returncode,
              "worker_head": os.environ["GITHUB_SHA"]}
    if proc.returncode:
        print((proc.stdout + proc.stderr).decode(errors="replace")[-12000:], flush=True)
    return proc, record


if sys.argv[1] == "replay":
    assemble()
    comparison = root / "reference/research/math-fleet/workers/w402"
    args = ["node", str(work / "domain-width/replay.mjs"), str(comparison),
            str(result / "GuardedCandidate.lean"), "--guarded"]
    proc, receipt = run_record(args, "physical", env={**os.environ, "PYTHON": sys.executable})
    proc.check_returncode()
    rows = json.loads(proc.stdout)
    totals = {k: sum(row[k] for row in rows) for k in
              ("embeddings", "mixed", "identical", "guardedComparisons", "scalarFieldTests")}
    assert [row["order"] for row in rows] == list(range(3, 22))
    assert totals == {"embeddings": 60254, "mixed": 46015, "identical": 46015,
                      "guardedComparisons": 14492650, "scalarFieldTests": 69430721}
    receipt.update(totals=totals, orders=len(rows))
    (result / "physical.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(totals), flush=True)
elif sys.argv[1] == "kernel":
    loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
    loader_blob = subprocess.check_output(["git", "hash-object", str(loader)], text=True).strip()
    if loader_blob != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("unexpected Lean loader")
    api = runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if api["KERNEL"] not in version:
        raise ValueError("incorrect kernel revision")
    success = True
    for file, declaration in [("Guarded", "W402.PackedSignatures.dominates"),
                              ("Columns", "W402.ColumnCheck.table_preserves_domains")]:
        source = area / (file + ".lean")
        args = [str(lean), "-j1", "-DwarningAsError=true", str(source)]
        proc, receipt = run_record(args, file, cwd=result)
        receipt.update(source_sha256=digest(source.read_bytes()), version=version)
        try:
            receipt["axioms"] = api["axioms"](proc.stdout.decode(), declaration)
            receipt["passed"] = proc.returncode == 0 and not proc.stderr
        except ValueError as exc:
            receipt.update(passed=False, error=str(exc))
        (result / (file + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
        print(file, receipt, flush=True)
        success = success and receipt["passed"]
    sys.exit(0 if success else 1)
else:
    raise ValueError("unknown mode")
