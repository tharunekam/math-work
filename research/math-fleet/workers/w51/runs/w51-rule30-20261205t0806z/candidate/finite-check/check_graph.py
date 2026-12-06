"""Replay the independently supplied W402 helper on the pinned W51 stock compiler."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import time

base = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
source = (base / "VertexLists.lean").read_bytes()
source_commit = "ae3928cc88423908bd7cb0f98406c165e5762f42"
source_path = "research/math-fleet/workers/w402/vertex-lists/VertexLists.lean"
blob = sha1(b"blob " + str(len(source)).encode() + bytes([0]) + source).hexdigest()
digest = sha256(source).hexdigest()
assert len(source) == 3325 and blob == "c2babf4d9dc1f661acd8c3a1b836fbb200b98570"
assert digest == "13fa44528a985ab08e613634f0911a189c56117e372a533a79255f9bbfe922bf"
assert not re.search(rb"\b(?:axiom|sorry|admit|sorryAx|native_decide)\b", source)
names = ["W402.VertexLists." + name for name in
         ("boundedFresh_spec", "boundedFresh_eq", "digit_pack", "digit_at")]
lean = str(Path(shutil.which("lean")).resolve())
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
(out / "VertexLists.lean").write_bytes(source)
args = [lean, "-j1", "--json", "-o", "VertexLists.olean", "VertexLists.lean"]
start = time.monotonic()
try:
    result = subprocess.run(args, cwd=out, capture_output=True, timeout=180)
except subprocess.TimeoutExpired as exc:
    result = subprocess.CompletedProcess(args, 124, exc.stdout or b"", exc.stderr or b"")
elapsed = time.monotonic() - start
(out / "VertexLists.stdout").write_bytes(result.stdout)
(out / "VertexLists.stderr").write_bytes(result.stderr)
rows = [json.loads(line) for line in result.stdout.splitlines()]
reports, raw = {}, []
for row in rows:
    if row.get("severity") != "information":
        continue
    data = row.get("data", "")
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data, re.DOTALL)
    if m and m[1] in names:
        reports[m[1]] = [x.strip() for x in m[2].split(",") if x.strip()]
        raw.append(data)
    else:
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms", data)
        if m and m[1] in names:
            reports[m[1]] = []
            raw.append(data)
object_path = out / "VertexLists.olean"
allowed = {"propext", "Classical.choice", "Quot.sound"}
accepted = (result.returncode == 0 and not result.stderr and
            not any(row.get("severity") in {"error","warning"} for row in rows) and
            set(reports) == set(names) and len(raw) == 4 and
            all(set(v) <= allowed for v in reports.values()) and
            object_path.is_file() and object_path.stat().st_size > 0)
receipt = {"owner": "W402", "source_commit": source_commit, "source_path": source_path,
           "source_blob": blob, "source_sha256": digest, "bytes": len(source),
           "command": args, "cwd": str(out), "version": version, "exit": result.returncode,
           "seconds": elapsed, "timeout_seconds": 180, "axioms": reports, "raw_reports": raw,
           "diagnostics": [r for r in rows if r.get("severity") in {"error","warning"}],
           "stdout_sha256": sha256(result.stdout).hexdigest(),
           "stderr_sha256": sha256(result.stderr).hexdigest(),
           "olean_sha256": sha256(object_path.read_bytes()).hexdigest() if object_path.is_file() else None,
           "passed": accepted}
(out / "VertexLists.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print("W402_CHECK " + json.dumps(receipt, ensure_ascii=True), flush=True)
sys.exit(0 if accepted else 1)
