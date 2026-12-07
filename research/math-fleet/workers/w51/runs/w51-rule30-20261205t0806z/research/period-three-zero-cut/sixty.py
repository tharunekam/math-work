"""Check the period-three residue theorem and every certificate page with stock Lean."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
checkout = workspace / "source"
output = workspace / "receipt"
output.mkdir(parents=True, exist_ok=True)
study = Path(__file__).resolve().parent
spec = json.loads((study / "stock-sixty.json").read_bytes())
units = spec["units"]
stage = sys.argv[1]
group = int(sys.argv[2]) if stage == "pages" else None
allowed = {"propext", "Quot.sound", "Classical.choice"}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def git(*args):
    return subprocess.check_output(["git", *args], cwd=checkout)

head = git("rev-parse", "HEAD").decode().strip()
assert head == os.environ["GITHUB_SHA"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version and spec["compiler"] in version

def read_source(name):
    unit = units[name]
    raw = git("cat-file", "blob", "HEAD:" + unit["path"])
    assert blob(raw) == unit["git"] and digest(raw) == unit["sha256"], name
    assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s", raw, re.M), name
    return raw

def reports(stdout):
    issues, axioms = [], {}
    for line in stdout.splitlines():
        if not line.strip():
            continue
        try:
            entry = json.loads(line)
        except ValueError:
            issues.append({"unparsed": line.decode(errors="replace")})
            continue
        if entry.get("severity") in ("warning", "error"):
            issues.append(entry)
        message = entry.get("data", "")
        none = re.fullmatch(r"'([^']+)' does not depend on any axioms", message, re.S)
        used = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", message, re.S)
        if none:
            axioms[none[1]] = []
        if used:
            axioms[used[1]] = [a.strip() for a in used[2].split(",") if a.strip()]
    return issues, axioms

def required_prints(name, axioms):
    return set(axioms) == set(units[name]["exports"]) and all(set(a) <= allowed for a in axioms.values())

plan = {("basis", None): spec["base"], ("join", None): [spec["final"]]}
for index, targets in enumerate(spec["groups"]):
    plan[("pages", index)] = targets
all_pages = [name for targets in spec["groups"] for name in targets]
assert len(all_pages) == len(set(all_pages)) == 64
assert set(plan[("basis", None)] + all_pages + [spec["final"]]) == set(units)
selected = {}
for path in (workspace / "imports").rglob("bundle.json"):
    bundle = json.loads(path.read_bytes())
    assert bundle["head"] == head and bundle["run_id"] == os.environ["GITHUB_RUN_ID"]
    assert bundle["version"] == version and bundle["archive_sha256"] == spec["archive_sha256"]
    key = bundle["stage"], bundle["group"]
    if set(bundle["records"]) != set(plan[key]):
        continue
    if not all(record["passed"] for record in bundle["records"].values()):
        continue
    attempt = int(bundle["attempt"])
    if key not in selected or selected[key][0] < attempt:
        selected[key] = attempt, path, bundle

objects = {}
for _, path, bundle in selected.values():
    for name, record in bundle["records"].items():
        assert name not in objects
        source = (path.parent / (name + ".lean")).read_bytes()
        stdout = (path.parent / (name + ".stdout")).read_bytes()
        stderr = (path.parent / (name + ".stderr")).read_bytes()
        obj = path.parent / (name + ".olean")
        assert source == read_source(name) and digest(source) == record["source_sha256"]
        assert record["source_git"] == units[name]["git"]
        assert obj.stat().st_size == record["olean_bytes"] > 0 and digest(obj.read_bytes()) == record["olean_sha256"]
        assert digest(stdout) == record["stdout_sha256"] and digest(stderr) == record["stderr_sha256"]
        issues, axioms = reports(stdout)
        assert record["passed"] and record["exit"] == 0 and not stderr
        assert not issues and not record["diagnostics"] and axioms == record["axioms"] and required_prints(name, axioms)
        objects[name] = obj
expected = [] if stage == "basis" else spec["base"] if stage == "pages" else spec["base"] + all_pages
assert set(objects) == set(expected)
paths = [str(output)] + sorted({str(obj.parent) for obj in objects.values()})
environment = {**os.environ, "LEAN_PATH": os.pathsep.join(paths)}
records = {}

def save():
    bundle = {"head": head, "run_id": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
              "stage": stage, "group": group, "version": version, "archive_sha256": spec["archive_sha256"],
              "ground_source_commit": spec["ground_source_commit"], "original_R2": spec["original_R2"],
              "records": records, "prerequisites": {n: digest(p.read_bytes()) for n, p in objects.items()}}
    (output / "bundle.json").write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")

for name in plan[(stage, group)]:
    raw = read_source(name)
    imports = [q.decode() for q in re.findall(rb"^import\s+([\w.]+)", raw, re.M)]
    assert all(n in units or n == "Init" for n in imports), (name, imports)
    assert all(n in objects or n in records or n == "Init" for n in imports), (name, imports)
    blocked = [n for n in imports if n in records and not records[n]["passed"]]
    if blocked:
        records[name] = {"passed": False, "blocked_by": blocked}
        save()
        continue
    source = output / (name + ".lean")
    obj = output / (name + ".olean")
    assert not source.exists() and not obj.exists()
    source.write_bytes(raw)
    command = ["lean", "-j1", "--json", "-o", obj.name, source.name]
    start = time.monotonic()
    try:
        process = subprocess.run(command, cwd=output, env=environment, capture_output=True, timeout=3500)
        code, stdout, stderr = process.returncode, process.stdout, process.stderr
    except subprocess.TimeoutExpired as exc:
        code, stdout, stderr = 124, exc.stdout or b"", exc.stderr or b""
    (output / (name + ".stdout")).write_bytes(stdout)
    (output / (name + ".stderr")).write_bytes(stderr)
    issues, axioms = reports(stdout)
    size = obj.stat().st_size if obj.is_file() else 0
    clean = code == 0 and size > 0 and not stderr and not issues and required_prints(name, axioms)
    records[name] = {"source_sha256": digest(raw), "source_git": blob(raw),
                     "command": command, "cwd": str(output), "seconds": round(time.monotonic() - start, 3),
                     "exit": code, "olean_bytes": size, "olean_sha256": digest(obj.read_bytes()) if size else None,
                     "stdout_sha256": digest(stdout), "stderr_sha256": digest(stderr),
                     "diagnostics": issues, "axioms": axioms, "imports": imports, "passed": bool(clean)}
    print("W51_TRIPLE_RECORD", name, json.dumps(records[name], sort_keys=True), flush=True)
    print("W51_TRIPLE_STDOUT", name, stdout.hex(), flush=True)
    print("W51_TRIPLE_STDERR", name, stderr.hex(), flush=True)
    save()

raise SystemExit(0 if all(item["passed"] for item in records.values()) else 1)
