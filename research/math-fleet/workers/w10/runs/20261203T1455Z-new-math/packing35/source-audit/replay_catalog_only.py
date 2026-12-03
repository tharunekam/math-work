"""Replay only the pinned <=3-hole, 17-square corner catalog certificate."""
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
OUT = Path("/tmp/w10-180210011b6a-packing/catalog-replay")
SOLVER = Path("/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical")
NODE = shutil.which("node") or os.environ.get("CODEX_PRIMARY_RUNTIME_NODE")
if not NODE:
    raise SystemExit("Node.js is required for the supplied independent checker.")

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n")

assert subprocess.check_output(["git", "-C", str(SOURCE), "rev-parse", "HEAD"], text=True).strip() == PIN
source_names = ("prior_model.py", "endpoint.py", "system_geometry.py", "audit.py",
                "trim.py", "check_lrat.mjs", "fixed-hashes.json", "local-controls.json")
source_hashes = {}
for name in source_names:
    expected = subprocess.check_output(["git", "-C", str(SOURCE), "show", f"{PIN}:{name}"])
    actual = (SOURCE / name).read_bytes()
    assert actual == expected, f"Tracked source changed: {name}"
    source_hashes[name] = hashlib.sha256(actual).hexdigest()

version = subprocess.check_output([str(SOLVER), "--version"], text=True).strip()
assert version == "2.1.2", version
OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(SOURCE))
from audit import check_encoding, check_local_controls
from system_geometry import problem
from trim import trim

records = json.loads((SOURCE / "local-controls.json").read_bytes())
table = [row[0] for row in records]
assert json.loads((SOURCE / "projections-17.json").read_bytes()) == table
check_local_controls(records, table)
data = problem(cert_pattern=True)
placements = check_encoding("catalog-proof", data, table)
tiles, hv, nvars, clauses, groups, caps = data
reference = json.loads((SOURCE / "fixed-hashes.json").read_bytes())["catalog-proof"]
cnf = OUT / "catalog-proof.cnf"
with cnf.open("w", encoding="ascii", newline="\n") as stream:
    stream.write(f"p cnf {nvars} {len(clauses)}\n")
    for clause in clauses:
        stream.write(" ".join(map(str, clause)) + " 0\n")
assert digest(cnf) == reference["cnf_sha256"]
preflight = {
    "source_revision": PIN,
    "source_url": "https://gist.github.com/lania980/856178980c492ca971b36582403e0028/" + PIN,
    "source_sha256": source_hashes,
    "solver": str(SOLVER),
    "solver_version": version,
    "solver_sha256": digest(SOLVER),
    "positive_controls_passed": 662,
    "two_hole_patterns": 4,
    "three_hole_patterns": 658,
    "catalog_patterns_sha256": digest(SOURCE / "projections-17.json"),
    "variables": nvars,
    "input_clauses": len(clauses),
    "legal_placements": placements,
    "required_cells": len(hv),
    "cnf_path": str(cnf),
    "cnf_sha256": digest(cnf),
    "cnf_matches_published_hash": True,
    "geometry_clause_audit_passed": True,
}
write_json(OUT / "preflight.json", preflight)
print(json.dumps({"stage": "prepared", "variables": nvars, "clauses": len(clauses),
                  "cnf_sha256": preflight["cnf_sha256"], "controls": 662}), flush=True)
raw = OUT / "catalog-proof.raw.lrat"
command = [str(SOLVER), "-c", "350000", "--seed=0", "--quiet", "--lrat",
           "--no-binary", str(cnf), str(raw)]
started = time.monotonic()
with (OUT / "solver.log").open("wb") as log:
    status = subprocess.run(command, cwd=OUT, stdout=log, stderr=subprocess.STDOUT).returncode
elapsed = time.monotonic() - started
solver_result = {"command": command, "exit_code": status, "seconds": elapsed}
write_json(OUT / "solver-result.json", solver_result)
print(json.dumps({"stage": "solver_finished", **solver_result}), flush=True)
assert status == 20, f"Expected UNSAT exit20, got {status}; preserved logs."

compressed = OUT / "proofs" / "catalog-proof.lrat.xz"
trim_result = trim(raw, cnf, compressed)
for key in ("cnf_sha256", "proof_sha256", "retained"):
    assert trim_result[key] == reference[key], (key, trim_result[key], reference[key])
trimmed = OUT / "catalog-proof.trimmed.lrat"
with lzma.open(compressed, "rb") as src, trimmed.open("wb") as dst:
    shutil.copyfileobj(src, dst)
assert digest(trimmed) == reference["proof_sha256"]
check_command = [NODE, str(SOURCE / "check_lrat.mjs"), str(cnf), str(trimmed)]
checked = subprocess.run(check_command, cwd=OUT, capture_output=True)
(OUT / "checker.stdout.json").write_bytes(checked.stdout)
(OUT / "checker.stderr.log").write_bytes(checked.stderr)
assert checked.returncode == 0, checked.stderr.decode("utf-8", "replace")
result = json.loads(checked.stdout)
assert result["empty"] is True
assert result["inputClauses"] == len(clauses)
assert result["derived"] == reference["retained"]
receipt = {
    "schema": "a214294-corner-catalog-replay-v1",
    "scope": "Computational replay of the prior unrestricted 17x17 corner <=3-hole catalog-exhaustiveness lemma only. No full-board search or root proof.",
    **preflight,
    "solver_result": solver_result,
    "raw_proof_path": str(raw),
    "raw_proof_sha256": digest(raw),
    "trim_result": trim_result,
    "published_reference": reference,
    "compressed_proof_path": str(compressed),
    "compressed_proof_sha256": digest(compressed),
    "trimmed_proof_path": str(trimmed),
    "trimmed_proof_sha256": digest(trimmed),
    "trimmed_proof_matches_published_hash": True,
    "checker_command": check_command,
    "checker_exit_code": checked.returncode,
    "checker_result": result,
    "empty_clause_verified": True,
    "lean_kernel_checked": False,
    "conclusion": "The independently checked RUP contradiction establishes computational completeness of the 4 two-hole and658 three-hole corner patterns for the audited physical encoding. A Lean semantic bridge and kernel replay remain separate obligations.",
}
write_json(OUT / "receipt.json", receipt)
write_json(HERE / "catalog-replay-receipt.json", receipt)
print(json.dumps({"stage": "verified", "receipt": str(HERE / "catalog-replay-receipt.json"),
                  "empty": result["empty"], "retained_steps": result["derived"],
                  "cnf_sha256": digest(cnf), "proof_sha256": digest(trimmed),
                  "solver_seconds": elapsed}), flush=True)
