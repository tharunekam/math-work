"""Replay one disjoint subset of the source-bound seven-spaced deadline catalogue."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

root, project, sponsor, out = (Path(x).resolve() for x in sys.argv[1:5])
mode = sys.argv[5]
base = root / "foundation"
out.mkdir(parents=True, exist_ok=True)
spec = json.loads((project / "manifest.json").read_text(encoding="utf-8"))
def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
def original(repo, path):
    return git(repo, "cat-file", "blob", "HEAD:" + path.relative_to(repo).as_posix())
source_head = git(root, "rev-parse", "HEAD").decode().strip()
assert source_head == os.environ["GITHUB_SHA"]
assert git(sponsor, "rev-parse", "HEAD").decode().strip() == spec["sponsor"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert spec["compiler"] in version and "4.35.0" in version
env = {**os.environ, "LEAN_PATH": str(out)}
records = {}
streams = {}
def save():
    data = {"commit": source_head, "sponsor": spec["sponsor"], "lean": version,
            "archive_sha256": spec["archive_sha256"], "modules": records}
    (out / "checker.json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
def stage(name):
    if name in streams:
        return
    is_worker = name in spec["worker"]
    rel = name.replace(".", "/")
    if is_worker:
        item = spec["worker"][name]
        data = original(root, (root / item["repository_path"]) if "repository_path" in item else (project / item["path"]))
        assert blob(data) == item["git"] and sha(data) == item["sha256"]
        assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s", data, re.M)
        wanted = item["exports"]
        source_git = item["git"]
    else:
        item = spec["sponsor_modules"][name]
        data = original(sponsor, sponsor / "lean" / (rel + ".lean"))
        assert blob(data) == item["sha"] and len(data) == item["bytes"]
        source_git = item["sha"]
        wanted = []
    dependencies = []
    for dep in re.findall(rb"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([\w.]+)", data, re.M):
        dep = dep.decode()
        if dep.startswith(("Ruliology.", "W51")):
            assert dep in spec["sponsor_modules"] or dep in spec["worker"]
            dependencies.append(dep)
            stage(dep)
    streams[name] = (rel, data, source_git, dependencies, wanted)
foundation = {spec["roots"]["foundation"], spec["roots"]["sample"]} | set(spec["sponsor_modules"])
if mode == "foundation":
    stage(spec["roots"]["sample"])
    assert set(streams) == foundation
    previous = {}
else:
    shard = int(mode)
    groups = [name for group in spec["shards"] for name in group]
    assert len(groups) == len(set(groups))
    assert set(groups) == set(spec["worker"]) - {spec["roots"]["foundation"], spec["roots"]["sample"]}
    selected = spec["shards"][shard]
    assert selected
    for name in selected:
        stage(name)
    result = json.loads((base / "checker.json").read_bytes())
    assert result["commit"] == source_head and result["sponsor"] == spec["sponsor"]
    assert result["lean"] == version and result["archive_sha256"] == spec["archive_sha256"]
    previous = result["modules"]
    assert set(previous) == foundation and all(m["passed"] for m in previous.values())
    assert set(streams) - foundation == set(selected)
for name,(rel,data,source_git,deps,want) in streams.items():
    path = out / (rel+".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    failed = [n for n in deps if not records[n]["passed"]]
    record = {"module":name, "source_git":source_git, "compiled_git":blob(data),
              "source_sha256":sha(data), "depends_on":deps, "expected_exports":want, "passed":False}
    records[name] = record
    if failed:
        record["blocked_by"] = failed
        save()
        continue
    if name in previous:
        cached = previous[name]
        assert cached["source_git"] == source_git and cached["source_sha256"] == sha(data)
        assert cached["command"] == ["lean","-j1","--json","-o",rel+".olean",rel+".lean"]
        assert cached["exit"] == 0 and cached["olean_bytes"] > 0 and not cached["diagnostics"]
        assert set(want) <= set(cached["axioms"])
        paths = cached["object_files"]
        assert rel+".olean" in paths and paths[rel+".olean"] == cached["olean_sha256"]
        for dest,digest in paths.items():
            assert dest in [rel+s for s in (".olean",".olean.server",".olean.private",".ir",".olean.ir")]
            data_in = (base / dest).read_bytes()
            assert data_in and sha(data_in) == digest
            (out / dest).write_bytes(data_in)
        for suffix in ("stdout","stderr"):
            raw = (base / (rel+"."+suffix)).read_bytes()
            assert sha(raw) == cached[suffix+"_sha256"]
            (out / (rel+"."+suffix)).write_bytes(raw)
        record.update(cached)
        record["verified_against_original_foundation"] = True
        save()
        continue
    ts = time.monotonic()
    cmd = ["lean","-j1","--json","-o",rel+".olean",rel+".lean"]
    print("Checking",name,flush=True)
    try:
        p = subprocess.run(cmd,cwd=out,env=env,capture_output=True,timeout=9000)
        status, stdout, stderr = p.returncode,p.stdout,p.stderr
    except subprocess.TimeoutExpired as exc:
        status, stdout, stderr = 124,exc.stdout or b"",exc.stderr or b""
    (out/(rel+".stdout")).write_bytes(stdout)
    (out/(rel+".stderr")).write_bytes(stderr)
    ax = {}
    diagnostic = []
    for line in stdout.splitlines():
        if not line.strip():
            continue
        try:
            m = json.loads(line)
        except ValueError:
            diagnostic.append({"unparsed":line.decode(errors="replace")})
            continue
        if m.get("severity") in ("warning","error"):
            diagnostic.append(m)
        text = m.get("data","")
        z = re.fullmatch(r"'([^']+)' does not depend on any axioms",text,re.S)
        u = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
        if z:
            ax[z[1]] = []
        if u:
            ax[u[1]] = [x.strip() for x in u[2].split(",") if x.strip()]
    obj = out/(rel+".olean")
    size = obj.stat().st_size if obj.exists() else 0
    clean = status == 0 and not stderr and not diagnostic and size > 0
    clean = clean and set(want) <= set(ax) and all(set(v) <= {"propext","Classical.choice","Quot.sound"} for v in ax.values())
    objects = {}
    for suffix in (".olean",".olean.server",".olean.private",".ir",".olean.ir"):
        sidecar = out / (rel+suffix)
        if sidecar.exists() and sidecar.stat().st_size > 0:
            objects[rel+suffix] = sha(sidecar.read_bytes())
    record.update(object_files=objects,command=cmd,exit=status,elapsed_seconds=round(time.monotonic()-ts,3),
                  stdout_sha256=sha(stdout),stderr_sha256=sha(stderr),diagnostics=diagnostic,
                  axioms=ax,olean_bytes=size,olean_sha256=sha(obj.read_bytes()) if size else None,passed=clean)
    print(name,status,clean,diagnostic,flush=True)
    save()
raise SystemExit(0 if all(r["passed"] for r in records.values()) else 1)
