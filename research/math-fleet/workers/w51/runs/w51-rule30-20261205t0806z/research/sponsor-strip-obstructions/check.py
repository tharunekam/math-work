"""Check independent periodic backgrounds and causal seed tests against the original sponsor release."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8")
root, study, sponsor, out = map(lambda s: Path(s).resolve(), sys.argv[1:])
out.mkdir(exist_ok=True)
manifest = json.loads((study / "manifest.json").read_bytes())
def sha(data):
    return hashlib.sha256(data).hexdigest()
def git(directory, *args):
    return subprocess.check_output(["git", *args], cwd=directory, text=True).strip()
assert git(root, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
assert git(sponsor, "rev-parse", "HEAD") == manifest["sponsor"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert manifest["lean"] in version
(out / "version.txt").write_text(version + "\n", encoding="utf-8")
env = {**os.environ, "LEAN_PATH": str(out)}
records = []
inputs = []
seen = set()
dependencies = {}
verdict = {}
def stage(module):
    if module in seen:
        return
    worker = module in manifest["roots"]
    relative = module.replace(".", "/")
    path = (root / manifest["roots"][module]) if worker else sponsor / "lean" / (relative + ".lean")
    repository = root if worker else sponsor
    immutable = "HEAD:" + path.relative_to(repository).as_posix()
    data = subprocess.check_output(["git", "cat-file", "blob", immutable], cwd=repository)
    text = data.decode("utf-8")
    imports = re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+([A-Za-z0-9_.]+)", text, re.M)
    dependencies[relative] = [dep.replace(".", "/") for dep in imports if dep.startswith("Ruliology.") or dep in manifest["roots"]]
    for dep in imports:
        if dep.startswith("Ruliology.") or dep in manifest["roots"]:
            stage(dep)
        elif dep.startswith("W51"):
            raise ValueError("Unpinned worker dependency " + dep)
    seen.add(module)
    inputs.append((repository, path, relative, worker, data))
for module in manifest["roots"]:
    stage(module)
assert "Ruliology.CellularAutomata.Rule30LongRunTails" in seen
assert set(manifest["roots"]) <= seen
for repo, original, module, worker, data in inputs:
    blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert blob == git(repo, "rev-parse", "HEAD:"+original.relative_to(repo).as_posix())
    if worker:
        assert sha(data) == manifest["source_sha256"][module]
        assert not re.search(rb"\b(sorry|admit|sorryAx|native_decide)\b", data)
    src = out / (module+".lean")
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(data)
    cmd = ["lean","-j1","--json","-o",module+".olean",module+".lean"]
    blocked = [dep for dep in dependencies[module] if not verdict.get(dep, False)]
    if blocked:
        records.append(dict(module=module, source_sha256=sha(data), source_blob=blob,
                            passed=False, skipped_for_failed_prerequisite=blocked))
        verdict[module] = False
        continue
    proc = subprocess.run(cmd, cwd=out, env=env, capture_output=True)
    (out / (module+".stdout")).write_bytes(proc.stdout)
    (out / (module+".stderr")).write_bytes(proc.stderr)
    messages = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    bad = [m for m in messages if m.get("severity") in ("error","warning")]
    axes = {}
    for message in messages:
        s = message.get("data","")
        no = re.fullmatch(r"'([^']+)' does not depend on any axioms",s,re.S)
        dep = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S)
        if no: axes[no[1]]=[]
        if dep: axes[dep[1]]=[v.strip() for v in dep[2].split(",")]
    required = re.findall(r"^#print axioms ([\w.]+)",data.decode(),re.M)
    obj = out / (module+".olean")
    clean = proc.returncode==0 and not bad and not proc.stderr and obj.exists() and obj.stat().st_size>0
    if worker:
        clean = clean and bool(required) and len(required)==len(axes) and all(any(a==r or a.endswith("."+r) for a in axes) for r in required) and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in axes.values())
    record=dict(module=module,source_sha256=sha(data),source_blob=blob,command=cmd,stdout_sha256=sha(proc.stdout),stderr_sha256=sha(proc.stderr),exit=proc.returncode,diagnostics=bad,axioms=axes,olean_bytes=obj.stat().st_size if obj.exists() else 0,olean_sha256=sha(obj.read_bytes()) if obj.exists() else None,passed=clean)
    verdict[module] = clean
    records.append(record)
    print(module, proc.returncode, clean, bad, flush=True)
    if worker:
        print("W51_STRIP_RECORD " + json.dumps(record, sort_keys=True), flush=True)
        print("W51_STRIP_STDOUT " + module + " " + proc.stdout.hex(), flush=True)
        print("W51_STRIP_STDERR " + module + " " + proc.stderr.hex(), flush=True)
    (out/"checker.json").write_text(json.dumps(dict(source=os.environ["GITHUB_SHA"],sponsor=manifest["sponsor"],lean=version,release=manifest["archive_sha256"],records=records),indent=2)+"\n",encoding="utf-8")
(out/"checker.json").write_text(json.dumps(dict(source=os.environ["GITHUB_SHA"],sponsor=manifest["sponsor"],lean=version,release=manifest["archive_sha256"],records=records),indent=2)+"\n",encoding="utf-8")
raise SystemExit(0 if len(records)==len(inputs) and all(r["passed"] for r in records) else 1)

