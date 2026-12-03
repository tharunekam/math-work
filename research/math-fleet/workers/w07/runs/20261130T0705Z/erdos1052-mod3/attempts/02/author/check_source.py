#!/usr/bin/env python3
"""Verify the frozen source package, then run the unchanged repository linter."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--repo", type=Path, required=True)
args = parser.parse_args()
base = Path(__file__).resolve().parent
rid = "Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3"
target = rid + ".H1"
expected_sha256 = "07100abc275e388dbfdbc3a17aafdb67f7457f58efea046fde6c377abc30e7c7"
expected_module = "OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R3"
expected_type = "OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R3.H1"

def digest(path):
    raw = path.read_bytes()
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }

candidate = base / (target + ".lean")
candidate_digest = digest(candidate)
assert candidate_digest["sha256"] == expected_sha256, candidate_digest
code = re.sub(r"/\-.*?\-/", "", candidate.read_text(), flags=re.S)
assert re.findall(r"^import (.+)$", code, re.M) == [expected_module]
assert len(re.findall(r"^theorem ", code, re.M)) == 1
assert re.search(r"theorem OMA\.solution\s*:\s*" + re.escape(expected_type) + r"\s*:= by", code)
assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|opaque)\b", code)
assert digest(base / "proofs" / candidate.name)["sha256"] == expected_sha256

sources = {}
for category, filename, expected_blob in [
    ("reductions", rid + ".lean", "eafb101422076057818db4259acd1a3785e6e857"),
    ("proofs", rid + ".H2.lean", "ab8cabd9ac8480fdfa3430b654f4e2c8ba1a3811"),
]:
    source = base / "sources" / category / filename
    info = digest(source)
    assert info["git_blob"] == expected_blob, (str(source), info)
    sources[str(source.relative_to(base))] = info

reduction = (base / "sources" / "reductions" / (rid + ".lean")).read_text()
assert re.findall(r"^def (H[1-4]) : Prop :=", reduction, re.M) == ["H1", "H2", "H3", "H4"]
h1 = re.search(r"^def H1 : Prop :=\s*(.*?)(?=^/--)", reduction, re.M | re.S).group(1)
expected_h1 = "∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)"
assert " ".join(h1.split()) == expected_h1

linter = args.repo / "tools" / "lint.py"
linter_digest = digest(linter)
assert linter_digest["sha256"] == "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee"
run = subprocess.run(
    ["python3", "-I", str(linter), "proofs/" + candidate.name, str(args.repo / "data" / "catalog.json")],
    cwd=base, capture_output=True, text=True, check=False,
)
assert run.returncode == 0, (run.returncode, run.stdout, run.stderr)
lint_result = json.loads(run.stdout)
assert lint_result["ok"] is True and lint_result["errors"] == []
assert lint_result["target"] == expected_type and lint_result["imports"] == expected_module
report = {
    "ok": True,
    "candidate": {"path": candidate.name, **candidate_digest},
    "sources": sources,
    "linter": linter_digest,
    "lint_result": lint_result,
    "single_expected_import": True,
    "single_exact_theorem": True,
    "target_definition_exact": True,
    "actual_reduction_hypotheses": ["H1", "H2", "H3", "H4"],
    "compiler_checked": False,
    "kernel_acceptance_claimed": False,
}
output = base / "SELF_CHECK.json"
output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
print(json.dumps(report, ensure_ascii=False))
