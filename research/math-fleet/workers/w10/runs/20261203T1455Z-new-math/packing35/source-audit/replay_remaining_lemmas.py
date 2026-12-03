"""Sequential bounded replay of the five pinned 09:37 lemmas other than catalog."""
from pathlib import Path
import hashlib
import json
import lzma
import os
import shutil
import subprocess
import sys
import time

if not __debug__:
    raise SystemExit("Assertions must remain enabled.")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SOURCE = HERE / "release-0937"
PIN = "495a5e2f373c278093b098f5fce14fea72b1bca0"
OUT = Path("/tmp/w10-180210011b6a-packing/remaining-0937-replay")
SOLVER = Path("/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical")
NODE = shutil.which("node") or os.environ.get("CODEX_PRIMARY_RUNTIME_NODE")
LABELS = ("corner9-proof", "depth12-proof", "A0-proof", "A2-proof", "B-proof")
if not NODE:
    raise SystemExit("Node.js is required.")

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n")

assert subprocess.check_output(["git", "-C", str(SOURCE), "rev-parse", "HEAD"], text=True).strip() == PIN
source_names = ("prior_model.py", "endpoint.py", "system_geometry.py", "audit.py",
                "trim.py", "check_lrat.mjs", "fixed-hashes.json", "local-controls.json",
                "replay.py", "vector_counts.py")
source_hashes = {}
for name in source_names:
    expected = subprocess.check_output(["git", "-C", str(SOURCE), "show", f"{PIN}:{name}"])
    actual = (SOURCE / name).read_bytes()
    assert actual == expected, f"Tracked source changed: {name}"
    source_hashes[name] = hashlib.sha256(actual).hexdigest()
assert subprocess.check_output([str(SOLVER), "--version"], text=True).strip() == "2.1.2"
prior = json.loads((HERE / "catalog-replay-receipt.json").read_bytes())
assert prior["source_revision"] == PIN and prior["empty_clause_verified"]
assert prior["source_sha256"]["local-controls.json"] == source_hashes["local-controls.json"]
table = [row[0] for row in json.loads((SOURCE / "local-controls.json").read_bytes())]
assert json.loads((SOURCE / "projections-17.json").read_bytes()) == table
OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(SOURCE))
from audit import check_encoding
from replay import data_for
from trim import trim

references = json.loads((SOURCE / "fixed-hashes.json").read_bytes())
receipt = {
    "schema": "a214294-five-prior-lemmas-replay-v1",
    "source_revision": PIN,
    "source_url": "https://gist.github.com/lania980/856178980c492ca971b36582403e0028/" + PIN,
    "source_sha256": source_hashes,
    "solver": str(SOLVER),
    "solver_version": "2.1.2",
    "solver_sha256": digest(SOLVER),
    "solver_seed": 0,
    "solver_conflict_limit": 350000,
    "solver_wall_timeout_seconds": 300,
    "sequential_solver_jobs": True,
    "skipped_previously_verified_catalog": str(HERE / "catalog-replay-receipt.json"),
    "catalog_receipt_sha256": digest(HERE / "catalog-replay-receipt.json"),
    "scope": "Computational replay of five previously published dependency lemmas. No new full-board discovery and no Lean compilation.",
    "lean_kernel_checked": False,
    "cases": [],
    "complete": False,
}
destination = HERE / "remaining-lemmas-replay-receipt.json"

def checkpoint():
    write_json(OUT / "receipt.json", receipt)
    write_json(destination, receipt)

checkpoint()
for label in LABELS:
    ref = references[label]
    location = OUT / label
    location.mkdir(exist_ok=True)
    data = data_for(label)
    placements = check_encoding(label, data, table)
    tiles, hv, variables, clauses, groups, caps = data
    cnf = location / (label + ".cnf")
    with cnf.open("w", encoding="ascii", newline="\n") as stream:
        stream.write(f"p cnf {variables} {len(clauses)}\n")
        for clause in clauses:
            stream.write(" ".join(map(str, clause)) + " 0\n")
    actual_cnf = digest(cnf)
    assert actual_cnf == ref["cnf_sha256"], label
    case = {
        "label": label,
        "variables": variables,
        "input_clauses": len(clauses),
        "legal_placements": placements,
        "required_cells": len(hv),
        "group_sizes": [len(g) for g in groups],
        "caps": caps,
        "cnf_path": str(cnf),
        "cnf_sha256": actual_cnf,
        "cnf_matches_published_hash": True,
        "geometry_clause_audit_passed": True,
        "verified": False,
    }
    receipt["cases"].append(case)
    checkpoint()
    print(json.dumps({"stage": "prepared", "label": label, "clauses": len(clauses),
                      "cnf_sha256": actual_cnf}), flush=True)
    raw = location / (label + ".raw.lrat")
    command = [str(SOLVER), "-c", "350000", "--seed=0", "--quiet", "--lrat",
               "--no-binary", str(cnf), str(raw)]
    start = time.monotonic()
    try:
        with (location / "solver.log").open("wb") as log:
            status = subprocess.run(command, cwd=location, stdout=log,
                                    stderr=subprocess.STDOUT, timeout=300).returncode
    except subprocess.TimeoutExpired:
        case.update(status="timeout", solver_seconds=time.monotonic()-start, command=command)
        checkpoint()
        print(json.dumps({"stage": "timeout", "label": label}), flush=True)
        continue
    case.update(solver_exit_code=status, solver_seconds=time.monotonic()-start, command=command)
    checkpoint()
    if status != 20:
        case["status"] = "not_unsat"
        checkpoint()
        print(json.dumps({"stage": "not_unsat", "label": label, "exit_code": status}), flush=True)
        continue
    case["raw_proof_path"] = str(raw)
    case["raw_proof_sha256"] = digest(raw)
    compressed = location / (label + ".lrat.xz")
    trim_result = trim(raw, cnf, compressed)
    for key in ("cnf_sha256", "proof_sha256", "retained"):
        assert trim_result[key] == ref[key], (label, key, trim_result[key], ref[key])
    trimmed = location / (label + ".trimmed.lrat")
    with lzma.open(compressed, "rb") as src, trimmed.open("wb") as dst:
        shutil.copyfileobj(src, dst)
    assert digest(trimmed) == ref["proof_sha256"]
    command_check = [NODE, str(SOURCE / "check_lrat.mjs"), str(cnf), str(trimmed)]
    checked = subprocess.run(command_check, cwd=location, capture_output=True, timeout=300)
    (location / "checker.stdout.json").write_bytes(checked.stdout)
    (location / "checker.stderr.log").write_bytes(checked.stderr)
    assert checked.returncode == 0, checked.stderr.decode("utf-8", "replace")
    result = json.loads(checked.stdout)
    assert result["empty"] is True and result["inputClauses"] == len(clauses)
    assert result["derived"] == ref["retained"]
    case.update(
        status="verified",
        verified=True,
        trim_result=trim_result,
        published_reference=ref,
        compressed_proof_path=str(compressed),
        compressed_proof_sha256=digest(compressed),
        trimmed_proof_path=str(trimmed),
        trimmed_proof_sha256=digest(trimmed),
        trimmed_proof_matches_published_hash=True,
        checker_command=command_check,
        checker_exit_code=checked.returncode,
        checker_result=result,
        empty_clause_verified=True,
    )
    write_json(location / "receipt.json", case)
    checkpoint()
    print(json.dumps({"stage": "verified", "label": label, "solver_seconds": case["solver_seconds"],
                      "retained_steps": result["derived"], "proof_sha256": digest(trimmed)}), flush=True)
receipt["complete"] = len(receipt["cases"]) == 5 and all(c["verified"] for c in receipt["cases"])
receipt["all_empty_clauses_verified"] = receipt["complete"]
checkpoint()
print(json.dumps({"stage": "finished", "complete": receipt["complete"], "receipt": str(destination),
                  "verified_labels": [c["label"] for c in receipt["cases"] if c["verified"]]}), flush=True)
if not receipt["complete"]:
    raise SystemExit(1)
