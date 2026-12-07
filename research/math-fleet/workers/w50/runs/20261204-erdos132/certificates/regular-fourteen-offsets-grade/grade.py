"""Grade the exact polynomial arithmetic and its Euclidean parameter consequences and keep one receipt each."""
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(os.environ["GITHUB_WORKSPACE"])
packet = pathlib.Path(__file__).resolve().parent
manifest = json.loads((packet / "manifest.json").read_text())
out = root / "regular-fourteen-offsets-check"
out.mkdir(exist_ok=True)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
mathlib = subprocess.check_output(["git", "-C", str(root / "formal/.lake/packages/mathlib"),
                                  "rev-parse", "HEAD"], text=True).strip()
if manifest["lean"][:12] not in version or manifest["mathlib"] != mathlib:
    raise RuntimeError((version, mathlib))
os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ.get("LEAN_PATH", "")
receipts = []
for row in manifest["modules"]:
    name = row["name"]
    source = (root / "evidence" / row["path"]).read_bytes()
    actual = hashlib.sha256(source).hexdigest()
    if actual != row["sha256"]:
        raise ValueError((name, "source digest", actual))
    (out / f"{name}.lean").write_bytes(source)
    cmd = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
    child = subprocess.run(cmd, cwd=out, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, check=False)
    stdout = child.stdout
    print(stdout, end="", flush=True)
    (out / (name + ".log")).write_text(stdout)
    reports = {k: [] for k in row["checks"]}
    found = set()
    for target in reports:
        m = re.search(r"'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]", stdout)
        if m:
            reports[target] = [v.strip() for v in m.group(1).split(",") if v.strip()]
            found.add(target)
        elif "'" + target + "' does not depend on any axioms" in stdout:
            found.add(target)
    approved = set(manifest["allowed"])
    okay = (child.returncode == 0 and found == set(reports)
            and all(set(ax).issubset(approved) for ax in reports.values()))
    item = dict(source_sha256=actual, source_commit=row["source"], exact_path=row["path"],
                command=cmd, exit=child.returncode, lean=version, mathlib=mathlib,
                run=os.environ["GITHUB_RUN_ID"], checker_commit=os.environ["GITHUB_SHA"],
                stdout_sha256=hashlib.sha256(stdout.encode()).hexdigest(),
                found=sorted(found), axioms=reports, passed=okay)
    receipts.append(item)
    (out / (name + ".json")).write_text(json.dumps(item, indent=2) + "\n")
(out / "verdict.json").write_text(json.dumps(receipts, indent=2) + "\n")
sys.exit(0 if all(x["passed"] for x in receipts) else 1)
