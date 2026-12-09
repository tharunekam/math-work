"""Compile the actual source dependency closure of the eight-line finite-space theorem."""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

formal, output = (Path(x).resolve() for x in sys.argv[1:3])
output.mkdir(parents=True, exist_ok=True)
build = formal / "e19-eight-full"
build.mkdir(exist_ok=True)
# Each locator is an immutable checkout and a worker-owned source directory.
origins = [(Path(v.split("=", 1)[0]).resolve(), v.split("=", 1)[1].strip("/"))
           for v in sys.argv[3:]]
if len(origins) != 3:
    raise ValueError("expected W47, W9061633 and W9061618 source checkouts")

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

pattern = re.compile(r"^import\s+([A-Za-z_][\w.]*)\s*(?:--.*)?$", re.M)
sources = []
for repo, prefix in origins:
    revision = git(repo, "rev-parse", "HEAD").decode().strip()
    index = {}
    listing = git(repo, "ls-tree", "-r", "-z", revision, "--", prefix)
    for rec in listing.split(b"\0"):
        if not rec:
            continue
        meta, raw_path = rec.split(b"\t", 1)
        path = raw_path.decode()
        if path.endswith(".lean"):
            _, kind, oid = meta.decode().split()
            if kind == "blob":
                index.setdefault(Path(path).stem, []).append((path, oid))
    sources.append((repo, revision, index))

def read(name):
    for repo, revision, index in sources:
        candidates = index.get(name, [])
        if not candidates:
            continue
        groups = {oid for _, oid in candidates}
        if len(groups) != 1:
            raise ValueError(f"different source blobs named {name} in {repo}: {candidates!r}")
        path, oid = min(candidates)
        data = git(repo, "show", f"{revision}:{path}")
        return data, {"module": name, "commit": revision, "path": path, "git_blob": oid,
                      "sha256": hashlib.sha256(data).hexdigest(), "bytes":len(data)}
    raise ValueError("unresolved workspace module " + name)

def external(module):
    return module.split(".", 1)[0] in {"Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop"}

required = {}
records = {}
def resolve(module):
    if module in required:
        return
    data, record = read(module)
    all_imports = pattern.findall(data.decode("utf-8"))
    deps = [dep for dep in all_imports if not external(dep)]
    required[module] = set(deps)
    records[module] = {**record,"imports":all_imports}
    (build / (module + ".lean")).write_bytes(data)
    for dep in deps:
        resolve(dep)

resolve("EightFullSupport")
(output/"source-manifest.json").write_text(json.dumps(records, indent=2, sort_keys=True)+"\n")
env = os.environ.copy()
env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
env["LEAN_NUM_THREADS"] = "2"
print("Source modules:", len(required), flush=True)
subprocess.run(["lean","--version"],env=env,cwd=build,check=True)
def compile_module(name):
    start = time.time()
    cmd = ["lean", "-DwarningAsError=true", "-o", name+".olean", name+".lean"]
    result = subprocess.run(cmd, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout.decode("utf-8","replace")
    (output/(name+".txt")).write_text(log)
    print(f"{name}: status={result.returncode} seconds={time.time()-start:.1f}", flush=True)
    if result.returncode != 0:
        for line in log.splitlines():
            if "error:" in line or "warning:" in line or "unsolved goals" in line:
                print(name, line, flush=True)
    return result.returncode

remaining = set(required)
done = set()
failures = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    futures = {}
    while remaining or futures:
        ready = sorted(n for n in remaining if required[n] <= done)
        for name in ready[:2-len(futures)]:
            remaining.remove(name)
            futures[pool.submit(compile_module,name)] = name
        if not futures:
            break
        finished, _ = concurrent.futures.wait(futures,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in finished:
            name = futures.pop(f)
            code = f.result()
            if code:
                failures[name] = code
            else:
                done.add(name)
status = {"compiled": sorted(done), "failed":failures,"blocked":sorted(remaining)}
(output/"build-status.json").write_text(json.dumps(status, indent=2, sort_keys=True)+"\n")
print("Build status:", status, flush=True)
if remaining or failures:
    raise SystemExit(1)
final = (output/"EightFullSupport.txt").read_text()
if not re.search(r"'Erdos19\.EightSearch\.color_eight_full_support' (?:depends on axioms:|does not depend on any axioms)",final):
    raise RuntimeError("missing final axiom audit")
for name in done:
    log = (output/(name+".txt")).read_text()
    for text in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log):
        if {a.strip() for a in text.split(",") if a.strip()} - {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError("unexpected axiom in "+name+": "+text)
print(final.strip(),flush=True)
