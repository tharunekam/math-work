"""Run the unmodified stock checker on the parent and both prospective children."""
import json
from pathlib import Path
import subprocess

root = Path("/repo")
out = Path("/out")
base = "opg-exact-colorings-of-graphs.R2.H2.R1"
parent = "OMA.R_opg_exact_colorings_of_graphs_R2.H2"
ns = "OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1"
targets = [
    ("parent", "reductions/"+base+".lean", parent, ns+".main", "reduction"),
    ("adjacent", "proofs/"+base+".H1.lean", ns+".H1", "OMA.solution", "step"),
    ("uniform", "proofs/"+base+".H2.lean", ns+".H2", "OMA.solution", "step"),
]
results = {}
for name, relative, expected, theorem, kind in targets:
    if name != "parent" and not results["parent"]["accepted"]:
        results[name] = {"accepted": False, "reason": "parent did not pass"}
        continue
    path = out/(name+"-verdict.json")
    cmd = ["bash", str(root/"tools/check.sh"), relative, str(path)]
    with (out/(name+"-checker.log")).open("wb") as log:
        try:
            rc = subprocess.run(cmd, cwd=root, stdout=log, stderr=subprocess.STDOUT, timeout=3350).returncode
        except subprocess.TimeoutExpired:
            rc = 124
    verdict = json.loads(path.read_bytes()) if path.exists() and path.stat().st_size else {}
    accepted = (rc == 0 and verdict.get("verdict") == "accepted" and verdict.get("ok") is True
                and verdict.get("errors") == [] and verdict.get("file") == relative
                and verdict.get("target") == expected and verdict.get("theorem") == theorem
                and verdict.get("type") == kind)
    results[name] = {"command": cmd, "exit": rc, "accepted": accepted,
                     "target": expected, "reason": verdict.get("reason", "no native verdict")}
    (out/"check-results.json").write_text(json.dumps(results, indent=2)+"\n")
(out/"check-results.json").write_text(json.dumps(results, indent=2)+"\n")
raise SystemExit(0 if all(row["accepted"] for row in results.values()) else 1)
