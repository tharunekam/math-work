"""Check the two repaired children against the indivisible, already accepted parent bytes."""
import hashlib
import os
import shutil
import json
from pathlib import Path
import subprocess

root = Path("/repo")
out = Path("/out")
base = "opg-exact-colorings-of-graphs.R2.H2.R1"
parent = "OMA.R_opg_exact_colorings_of_graphs_R2.H2"
ns = "OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1"
targets = [
    ("adjacent", "proofs/"+base+".H1.lean", ns+".H1", "OMA.solution", "step"),
    ("uniform", "proofs/"+base+".H2.lean", ns+".H2", "OMA.solution", "step"),
]
parent_bytes = (root / ("reductions/"+base+".lean")).read_bytes()
assert hashlib.sha256(parent_bytes).hexdigest()=="437378a010b84e9d6577f9f62624f0c959562412b522a8e90f17d9bbb1b1bb2c"
stock_receipt = Path("/parent-verdict.json").read_bytes()
assert hashlib.sha256(stock_receipt).hexdigest()=="4fde97951ed115bafcc1fbbb7c4c1ae6a76282c6332252a1f1314794b577c41f"
checked_parent = json.loads(stock_receipt)
assert checked_parent["verdict"]=="accepted" and checked_parent["target"]==parent and checked_parent["theorem"]==ns+".main"
(out/"retained-parent-verdict.json").write_bytes(stock_receipt)
results = {}
for name, relative, expected, theorem, kind in targets:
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
# The stock verdict intentionally truncates long logs. For a rejected child only,
# retain a separate non-admission diagnostic from Lean using the same pinned imports.
formal = Path(os.environ["OMA_FC"])
for name, relative, _, _, _ in targets:
    if results[name]["accepted"]:
        continue
    dest = formal/("UpperDiagnostic"+name.title()+".lean")
    shutil.copyfile(root/relative,dest)
    with (out/(name+"-complete-lean.jsonl")).open("wb") as stdout, (out/(name+"-complete-lean.stderr")).open("wb") as stderr:
        try:
            diag = subprocess.run(["lake","env","lean","-j1","--json",dest.name],cwd=formal,stdout=stdout,stderr=stderr,timeout=1800)
            status = diag.returncode
        except subprocess.TimeoutExpired:
            status = 124
    (out/(name+"-diagnostic.exit")).write_text(str(status)+"\n")
raise SystemExit(0 if all(row["accepted"] for row in results.values()) else 1)
