#!/usr/bin/env python3
"""Check the frozen source package and rerun the unchanged repository linter.

This verifies source identity and static admissibility only, never Lean acceptance.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--repo", required=True, type=Path)
args = parser.parse_args()
repo = args.repo.resolve()
base = Path(__file__).resolve().parent
rid = "Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47"
target = rid + ".H1"
expected_sha256 = "c9ce81b881fcdf93bc31b14c0e5eb9eef86ae6d61d00e907ac3f9e34c061718d"
expected_module = "OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47"
expected_type = "OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1"


def digest(path):
    raw = path.read_bytes()
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


candidate = base / "proofs" / (target + ".lean")
candidate_digest = digest(candidate)
assert candidate_digest["sha256"] == expected_sha256, candidate_digest
code = re.sub(r"/\-.*?\-/", "", candidate.read_text(), flags=re.S)
assert re.findall(r"^import (.+)$", code, re.M) == [expected_module]
assert re.findall(r"\bOMA(?:\.[A-Za-z0-9_]+)+", code) == ["OMA.solution", expected_type]
assert re.search(r"theorem OMA\.solution\s*:\s*" + re.escape(expected_type) + r"\s*:= by", code)
assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|opaque)\b", code)

sources = {}
for category, filename, expected_blob in [
    ("reductions", rid + ".lean", "39c3b79102e2499a996e5e54c6b69e6782e95088"),
    ("proofs", rid + ".H2.lean", "cd2a64bef0ab5b5e96c89b95a0ef4f3847aa2023"),
    ("related_reductions", "Erdos1052.erdos_1052.R5.H2.R2.H1.R1.lean", "2ee35507a34033e6655db3d3290cac5e6b60120e"),
]:
    source = base / "sources" / category / filename
    info = digest(source)
    assert info["git_blob"] == expected_blob, (str(source), info)
    sources[str(source.relative_to(base))] = info

reduction = base / "sources" / "reductions" / (rid + ".lean")
assert re.findall(r"^def (H[1-4]) : Prop :=", reduction.read_text(), re.M) == ["H1", "H2", "H3"]
linter = repo / "tools" / "lint.py"
linter_digest = digest(linter)
assert linter_digest["sha256"] == "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee"

# Reconstruct a temporary lint tree, so no symlinks or machine-specific paths
# need to be distributed with this research package.
with tempfile.TemporaryDirectory(prefix="source-check-", dir=base) as work:
    work = Path(work)
    (work / "proofs").mkdir()
    (work / "reductions").mkdir()
    lint_input = work / "proofs" / candidate.name
    shutil.copyfile(candidate, lint_input)
    shutil.copyfile(reduction, work / "reductions" / reduction.name)
    assert digest(lint_input)["sha256"] == expected_sha256
    run = subprocess.run(
        ["python3", "-I", str(linter), "proofs/" + candidate.name, str(repo / "data" / "catalog.json")],
        cwd=work, capture_output=True, text=True, check=False,
    )
assert run.returncode == 0, (run.returncode, run.stdout, run.stderr)
lint_result = json.loads(run.stdout)
assert lint_result["ok"] is True and lint_result["errors"] == []
assert lint_result["target"] == expected_type and lint_result["imports"] == expected_module
report = {
    "ok": True,
    "candidate": {"path": str(candidate.relative_to(base)), **candidate_digest},
    "sources": sources,
    "linter": linter_digest,
    "catalog": digest(repo / "data" / "catalog.json"),
    "lint_result": lint_result,
    "single_expected_import": True,
    "single_exact_solution_theorem": True,
    "uses_imported_conjecture_or_sibling_theorem": False,
    "actual_reduction_hypotheses": ["H1", "H2", "H3"],
    "compiler_checked": False,
    "kernel_acceptance_claimed": False,
}
(base / "SELF_CHECK.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
print(json.dumps(report, ensure_ascii=False))
