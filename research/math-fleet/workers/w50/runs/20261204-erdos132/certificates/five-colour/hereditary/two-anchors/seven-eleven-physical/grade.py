"""Replay the two finite boundary charts and the unconditional eleven-site theorem.
Each source is immutable or read from the exact triggering checkout. Canonical
imports are compiled byte-for-byte, including their unrelated scaffold theorem.
"""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
HEAD = os.environ["GITHUB_SHA"]
MANIFEST = json.loads((HERE / "modules.json").read_text())
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
environment = dict(os.environ)
environment["LEAN_PATH"] = str(OUT) + os.pathsep + environment.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], text=True, env=environment).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise RuntimeError(version)
rows = MANIFEST["modules"]
def prepare(row):
    if row["ref"] == "HEAD":
        data = (ROOT / "paper" / row["path"]).read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/{row['repo']}/{row['ref']}/{row['path']}"
        for i in range(5):
            try:
                with urllib.request.urlopen(url, timeout=75) as stream:
                    data = stream.read()
                break
            except OSError:
                if i == 4:
                    raise
                time.sleep(2**i)
    if hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError("bad immutable source: " + row["module"])
    dest = OUT / (row["module"].replace(".", "/") + ".lean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
    return dest

with concurrent.futures.ThreadPoolExecutor(max_workers=7) as pool:
    sources = list(pool.map(prepare, rows))
wanted = set(MANIFEST["required"])
receipt = {"source": HEAD, "lean": version, "mathlib": MANIFEST["mathlib"], "modules": []}
failed = set()
seen = set()
def checkpoint():
    (OUT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
for row, source in zip(rows, sources):
    name = row["module"]
    blocked = sorted(set(row["imports"]) & failed)
    if blocked:
        failed.add(name)
        receipt["modules"].append({"name": name, "blocked_by": blocked})
        checkpoint()
        continue
    path = str(source.relative_to(OUT))
    command = ["lean", "-j1", "-o", path[:-5] + ".olean", path]
    result = subprocess.run(command, cwd=OUT, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    stdout = result.stdout.decode("utf8")
    print(name, result.returncode, stdout, flush=True)
    expected = set(re.findall(r"^#print axioms ([\w.]+)", source.read_text(encoding="utf8"), re.M))
    reports = dict(REPORT.findall(stdout))
    bad_axioms = {key: val for key, val in reports.items() if set(filter(None, (x.strip() for x in val.split(",")))) - ALLOWED}
    missing = {decl for decl in expected if not any(key == decl or key.endswith("." + decl) for key in reports)}
    problem = result.returncode or bad_axioms or missing
    if row["repo"] != "lefttosolve2/open-math-agents" and ("declaration uses 'sorry'" in stdout or 'declaration uses `sorry`' in stdout):
        problem = True
    if problem:
        failed.add(name)
    else:
        seen.update(reports)
    receipt["modules"].append({"name": name, "sha256": row["sha256"], "exit_code": result.returncode,
                                "command": command, "stdout": stdout, "missing": sorted(missing),
                                "unapproved_axioms": bad_axioms, "passed": not problem})
    checkpoint()
receipt.update({"complete": not failed and wanted <= seen, "failed_modules": sorted(failed),
                "missing_required": sorted(wanted-seen)})
checkpoint()
if not receipt["complete"]:
    raise SystemExit(1)
