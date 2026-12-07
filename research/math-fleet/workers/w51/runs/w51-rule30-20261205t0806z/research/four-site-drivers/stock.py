"""Replay source-bound Rule 30 sparse certificates with the unmodified stock Lean kernel."""
from __future__ import annotations

from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    header = b"blob " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def objhash(path):
    return digest(path.read_bytes())


stage = sys.argv[1]
group = int(sys.argv[2]) if stage == "group" else None
workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
repo = workspace / "source"
study = Path(__file__).resolve().parent
output = workspace / "receipt"
output.mkdir(parents=True, exist_ok=True)
spec = json.loads((study / "stock-manifest.json").read_text())
head = git(repo, "rev-parse", "HEAD").decode().strip()
assert head == os.environ["GITHUB_SHA"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert spec["compiler"] in version and "4.33.1" in version
allowed = {"propext", "Quot.sound", "Classical.choice"}
units = spec["units"]
records = {}
restored = {}


def source_for(name):
    item = units[name]
    data = git(repo, "cat-file", "blob", "HEAD:" + item["path"])
    assert git_blob(data) == item["git"] and digest(data) == item["sha256"], name
    assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s", data, re.M), name
    return data


def imports_for(data):
    return [s.decode() for s in re.findall(rb"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([\w.]+)", data, re.M)]


def reports(stdout):
    diagnostics = []
    axioms = {}
    for line in stdout.splitlines():
        if not line.strip():
            continue
        try:
            message = json.loads(line)
        except ValueError:
            diagnostics.append({"unparsed": line.decode(errors="replace")})
            continue
        if message.get("severity") in ("warning", "error"):
            diagnostics.append(message)
        body = message.get("data", "")
        none = re.fullmatch(r"'([^']+)' does not depend on any axioms", body, re.S)
        depends = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", body, re.S)
        if none:
            axioms[none[1]] = []
        if depends:
            axioms[depends[1]] = [s.strip() for s in depends[2].split(",") if s.strip()]
    return diagnostics, axioms


def axiom_check(name, actual):
    return set(actual) == set(units[name]["exports"]) and all(set(a) <= allowed for a in actual.values())


basis = spec["original_dependency_inputs"] + spec["foundation"]
pages = [name for g in spec["groups"] for name in g["modules"]]
assert len(pages) == len(set(pages)) == 85
stage_modules = {
    ("base", None): basis,
    ("join", None): spec["aggregate"],
    ("canonical", None): spec["canonical"],
    ("sieve", None): spec["sieve"],
}
stage_modules.update({("group", g["id"]): g["modules"] for g in spec["groups"]})
# Rerunning just one failed job can retain successful upstream artifacts from
# an earlier attempt of the same immutable run. Prefer the latest complete check.
selected = {}
for path in sorted((workspace / "imports").rglob("bundle.json")):
    candidate = json.loads(path.read_text())
    assert candidate["run_id"] == os.environ["GITHUB_RUN_ID"]
    assert candidate["commit"] == head and candidate["lean"] == version
    key = candidate["stage"], candidate["group"]
    if set(candidate["records"]) != set(stage_modules[key]):
        continue
    if not all(r["passed"] for r in candidate["records"].values()):
        continue
    attempt = int(candidate["attempt"])
    if key not in selected or attempt > selected[key][0]:
        selected[key] = attempt, path, candidate

for _, path, bundle in selected.values():
    assert bundle["commit"] == head and bundle["lean"] == version
    assert bundle["compiler"] == spec["compiler"] and bundle["archive_sha256"] == spec["archive_sha256"]
    for name, record in bundle["records"].items():
        assert name not in restored and name in units
        obj = path.parent / (name + ".olean")
        stdout = (path.parent / (name + ".stdout")).read_bytes()
        stderr = (path.parent / (name + ".stderr")).read_bytes()
        assert obj.is_file() and obj.stat().st_size == record["olean_bytes"] > 0
        assert objhash(obj) == record["olean_sha256"]
        assert digest(stdout) == record["stdout_sha256"] and digest(stderr) == record["stderr_sha256"]
        assert digest((path.parent / (name + ".lean")).read_bytes()) == units[name]["sha256"]
        assert record["source_git"] == units[name]["git"] and record["source_sha256"] == units[name]["sha256"]
        assert record["passed"] and record["exit"] == 0 and not stderr and not record["diagnostics"]
        diagnostics, axioms = reports(stdout)
        assert not diagnostics and axioms == record["axioms"] and axiom_check(name, axioms)
        restored[name] = obj

if stage == "base":
    required, targets = [], basis
elif stage == "group":
    required, targets = basis, spec["groups"][group]["modules"]
elif stage == "join":
    required, targets = basis + pages, spec["aggregate"]
elif stage == "canonical":
    required, targets = basis + pages + spec["aggregate"], spec["canonical"]
elif stage == "sieve":
    required, targets = basis, spec["sieve"]
else:
    raise ValueError(stage)
assert set(restored) == set(required)
assert len(pages) == len(set(pages)) == 85
environment = os.environ.copy()
work = output
if stage in ("canonical", "sieve"):
    work = workspace / "formal"
    assert git(work, "rev-parse", "HEAD").decode().strip() == spec["formal"]
    assert git(work, "rev-parse", "HEAD:FormalConjectures/Other/Rule30.lean").decode().strip() == spec["canonical_rule30_blob"]
    assert git(work / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip() == spec["mathlib"]
    core = work / ".lake/build/lib/lean"
    assert core.is_dir()
    for name, src in restored.items():
        dest = core / (name + ".olean")
        assert not dest.exists()
        shutil.copyfile(src, dest)
else:
    as_paths = [str(output)] + sorted({str(p.parent) for p in restored.values()})
    environment["LEAN_PATH"] = os.pathsep.join(as_paths)


def save():
    bundle = {
        "stage": stage, "group": group, "run_id": os.environ["GITHUB_RUN_ID"],
        "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "commit": head, "lean": version,
        "compiler": spec["compiler"], "archive_sha256": spec["archive_sha256"],
        "canonical_main": spec["main"], "canonical_blob": spec["reduction_blob"],
        "prerequisites": {n: {"source": units[n]["git"], "olean_sha256": objhash(p)}
                          for n, p in restored.items()},
        "records": records,
    }
    (output / "bundle.json").write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")


for name in targets:
    data = source_for(name)
    dependency_names = imports_for(data)
    external = {"Init", "FormalConjectures.Other.Rule30"}
    if stage == "sieve":
        external.update(spec["sieve_external"])
    assert all(d in units or d in external for d in dependency_names), (name, dependency_names)
    assert all(d in restored or d in records or d in external for d in dependency_names), (name, dependency_names)
    failed = [d for d in dependency_names if d in records and not records[d]["passed"]]
    if failed:
        records[name] = {"passed": False, "blocked_by": failed}
        save()
        continue
    evidence = output / (name + ".lean")
    evidence.write_bytes(data)
    if stage in ("canonical", "sieve"):
        checkout = work / (name + ".lean")
        assert not checkout.exists()
        checkout.write_bytes(data)
        obj = core / (name + ".olean")
        cmd = ["lake", "env", "lean", "-j1", "--json", "-o", str(obj), name + ".lean"]
    else:
        obj = output / (name + ".olean")
        cmd = ["lean", "-j1", "--json", "-o", str(obj), name + ".lean"]
    assert not obj.exists()
    then = time.monotonic()
    try:
        proc = subprocess.run(cmd, cwd=work, env=environment, capture_output=True, timeout=3000)
        code, stdout, stderr = proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as exc:
        code, stdout, stderr = 124, exc.stdout or b"", exc.stderr or b""
    (output / (name + ".stdout")).write_bytes(stdout)
    (output / (name + ".stderr")).write_bytes(stderr)
    diagnostics, axioms = reports(stdout)
    size = obj.stat().st_size if obj.is_file() else 0
    if size and stage in ("canonical", "sieve"):
        shutil.copyfile(obj, output / (name + ".olean"))
    clean = code == 0 and size > 0 and not stderr and not diagnostics and axiom_check(name, axioms)
    record = {
        "command": cmd, "cwd": str(work), "exit": code, "seconds": round(time.monotonic() - then, 3),
        "source_git": units[name]["git"], "source_sha256": digest(data), "stdout_sha256": digest(stdout),
        "stderr_sha256": digest(stderr), "olean_bytes": size, "olean_sha256": objhash(obj) if size else None,
        "dependencies": dependency_names, "diagnostics": diagnostics, "axioms": axioms, "passed": bool(clean),
    }
    records[name] = record
    print("W51_FOUR_RECORD", name, json.dumps(record, sort_keys=True), flush=True)
    print("W51_FOUR_STDOUT", name, stdout.hex(), flush=True)
    print("W51_FOUR_STDERR", name, stderr.hex(), flush=True)
    save()

raise SystemExit(0 if records and all(r["passed"] for r in records.values()) else 1)
