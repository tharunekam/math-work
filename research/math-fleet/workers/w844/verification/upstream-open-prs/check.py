"""Recheck existing upstream PR heads with canonical lint and check.sh."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args], text=True).strip()


def main():
    work = Path(os.environ["GITHUB_WORKSPACE"])
    source = work / "work" / os.environ["WORKER"]
    canonical, formal, out = (work / name for name in ("canonical", "formal", "results"))
    spec = json.loads((source / "targets.json").read_text(encoding="utf-8"))
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if git(canonical, "rev-parse", "HEAD^") != spec["base"]:
        raise ValueError("Fresh test branch has a different upstream parent")
    if git(formal, "rev-parse", "HEAD") != os.environ["FCPIN"]:
        raise ValueError("Unexpected formal-conjectures checkout")
    checks = []
    for t in spec["targets"]:
        path = canonical / t["path"]
        if git(canonical, "hash-object", t["path"]) != t["blob"]:
            raise ValueError("Submitted proof bytes differ")
        if git(canonical, "hash-object", t["prerequisite"]) != t["prerequisite_blob"]:
            raise ValueError("Registered prerequisite differs")
        base = str(t["number"])
        stdout = out / (base + ".stdout")
        stderr = out / (base + ".stderr")
        verdict = out / (base + ".json")
        cmd = [os.environ["WORKER_BASH"], "tools/check.sh", t["path"], "../results/" + base + ".json"]
        with stdout.open("wb") as so, stderr.open("wb") as se:
            try:
                run = subprocess.run(cmd, cwd=canonical, stdout=so, stderr=se, timeout=1800)
                code = run.returncode
            except subprocess.TimeoutExpired:
                code = 124
        raw = json.loads(verdict.read_text(encoding="utf-8")) if verdict.is_file() and verdict.stat().st_size else None
        ok = code == 0 and raw is not None and raw.get("verdict") == "accepted"
        row = {**t, "base": spec["base"], "clean_commit": git(canonical, "rev-parse", "HEAD"),
               "formal": os.environ["FCPIN"], "mathlib": os.environ["MATHPIN"],
               "lean": version, "command": cmd, "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
               "stdout": stdout.read_text(encoding="utf-8", errors="replace"),
               "stderr": stderr.read_text(encoding="utf-8", errors="replace"),
               "exit": code, "accepted": ok, "stock_verdict": raw}
        checks.append(row)
        (out / (base + "-receipt.json")).write_text(json.dumps(row, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print("UPSTREAM_PR_STOCK", base, code, json.dumps(raw, ensure_ascii=False), flush=True)
    return 0 if all(row["accepted"] for row in checks) else 1


if __name__ == "__main__":
    sys.exit(main())
