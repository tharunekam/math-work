"""Compile the independently certified Meissel anchor and terminal transports at the catalog pins."""
import base64
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ws = Path(os.environ["GITHUB_WORKSPACE"])
fac = ws / "formal"
canon = ws / "canonical"
repo = ws / "work"
source = repo / "research/math-fleet/workers/w854/rank/meissel"
results = ws / "results"
branch = "research/math-fleet/w854"
allowed = {"propext", "Classical.choice", "Quot.sound"}
olean_dir = fac / ".lake/build/lib/lean"


def git(where, *cmd):
    return subprocess.check_output(["git", "-C", str(where), *map(str, cmd)], text=True).strip()


def preserve(label, record):
    record.update(run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                  worker=os.environ["GITHUB_SHA"], base=os.environ["BASE"], formal=os.environ["FCPIN"],
                  mathlib=os.environ["MATHPIN"])
    body = (json.dumps(record, indent=2) + "\n").encode()
    name = os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"] + "-" + label + ".json"
    (results / name).write_bytes(body)
    target = "repos/tharunekam/math-work/contents/research/math-fleet/workers/w854/verification/" + name
    payload = {"branch": branch, "message": "A247824 forward record pinned kernel " + label + " [skip ci]",
               "content": base64.b64encode(body).decode()}
    for attempt in range(4):
        result = subprocess.run(["gh", "api", "-X", "PUT", target, "--input", "-"],
                                input=json.dumps(payload), text=True, capture_output=True)
        if result.returncode == 0:
            return
        current = subprocess.run(["gh", "api", target + "?ref=" + branch], capture_output=True, text=True)
        expected = hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()
        if current.returncode == 0 and json.loads(current.stdout).get("sha") == expected:
            return
        time.sleep(2**attempt)
    raise RuntimeError(result.stderr[-900:])


def run(label, command, sourcefile=None):
    start = time.monotonic()
    with (results / (label + ".stdout")).open("wb") as out, (results / (label + ".stderr")).open("wb") as err:
        result = subprocess.run(command, cwd=fac, stdout=out, stderr=err)
    stdout = (results / (label+".stdout")).read_text(encoding="utf-8", errors="replace")
    stderr = (results / (label+".stderr")).read_text(encoding="utf-8", errors="replace")
    messages = []
    for line in stdout.splitlines():
        try:
            messages.append(json.loads(line))
        except ValueError:
            continue
    errors = [m for m in messages if isinstance(m, dict) and m.get("severity") == "error"]
    reports = [m["data"] for m in messages if isinstance(m, dict) and m.get("severity")=="information"
               and "axioms" in m.get("data","")]
    if sourcefile:
        expected = re.findall(r"^#print axioms ([\w.]+)", sourcefile.read_text(encoding="utf-8"), re.M)
    else:
        expected = []
    verified = {}
    for name in expected:
        text = next((m for m in reports if re.search(r"\x27(?:[\w.]+\.)?" + re.escape(name) + r"\x27", m)), "")
        match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", text)
        axioms = {a.strip() for a in match[1].split(",") if a.strip()} if match else set()
        verified[name] = (bool(match) or "does not depend on any axioms" in text) and axioms <= allowed
    ok = result.returncode == 0 and not errors and all(verified.values())
    record = {"command": command, "exit": result.returncode, "seconds": round(time.monotonic()-start,3),
              "accepted": ok, "verified": verified, "reports": reports, "errors": errors,
              "stderr": stderr, "stdout_sha256": hashlib.sha256(stdout.encode()).hexdigest(),
              "lean_version": (results/"lean-version.txt").read_text(encoding="utf-8").strip()}
    if sourcefile:
        record["source_sha256"] = hashlib.sha256(sourcefile.read_bytes()).hexdigest()
    if not ok:
        record["diagnostic_tail"] = stdout[-10000:]
    record["stdout"] = stdout
    preserve(label, record)
    print(label, result.returncode, record["seconds"], flush=True)
    if not ok:
        print(json.dumps(record,ensure_ascii=False)[-11000:], flush=True)
        return False
    return True


def compile_module(name, text):
    path = fac / (name + ".lean")
    path.write_text(text, encoding="utf-8")
    resolved = olean_dir / (name+".olean")
    return run(name, ["lake", "env", "lean", "-j1", "-M", "5200", "--json", "-o", str(resolved), path.name], path)


def main():
    results.mkdir(exist_ok=True)
    olean_dir.mkdir(parents=True, exist_ok=True)
    assert git(fac, "rev-parse", "HEAD") == os.environ["FCPIN"]
    assert git(fac / ".lake/packages/mathlib", "rev-parse", "HEAD") == os.environ["MATHPIN"]
    assert git(canon, "rev-parse", "HEAD") == os.environ["BASE"]
    source_ref = git(repo, "rev-parse", "HEAD")
    modules = {
        "SmallWheel": [],
        "W854ShortPeriod": ["SmallWheel"],
        "W854MeisselBridge": ["W854ShortPeriod"],
        "TerminalIntervals": [],
        "W854AnchorPilot": ["W854MeisselBridge"],
    }
    passed = {}
    for name, dependencies in modules.items():
        if any(not passed[dep] for dep in dependencies):
            passed[name] = False
            continue
        path = source / (name + ".lean")
        assert git(repo, "hash-object", path) == git(repo, "rev-parse", source_ref + ":" + path.relative_to(repo).as_posix())
        passed[name] = compile_module(name, path.read_text(encoding="utf-8"))
    if all(passed.values()):
        audit = """import TerminalIntervals
import W854AnchorPilot
#print axioms WheelTableA10425.fast_correct
#print axioms WheelTableA10425.prime_ok
#print axioms ShortPeriod30030.count_rough
#print axioms CompactRank10425Wheel.rank_of_computed
#print axioms W854.MeisselAnchor.count_264129227
#print axioms W854.TerminalIntervals.terminal17
#print axioms W854.TerminalIntervals.terminal19
"""
        passed["export-audit"] = compile_module("W854MeisselAudit", audit)
    preserve("meissel-summary", {"modules": passed, "scope": "One absolute anchor and two terminal transports"})
    return all(passed.values())


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
