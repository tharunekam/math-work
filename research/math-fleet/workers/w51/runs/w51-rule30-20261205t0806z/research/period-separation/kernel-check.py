"""Replay all pure-Init dependencies and retain the original kernel evidence."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

source, study, output = (Path(arg).resolve() for arg in sys.argv[1:4])
output.mkdir(parents=True, exist_ok=True)
spec = json.loads((study / "kernel-manifest.json").read_bytes())
def digest(data):
    return hashlib.sha256(data).hexdigest()
def dump(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
assert head == os.environ["GITHUB_SHA"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert spec["version"] in version and spec["compiler"] in version
env = {**os.environ, "LEAN_PATH": str(output)}
records = {}
for name, target in spec["modules"].items():
    data = (source / target["path"]).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    committed = subprocess.check_output(["git", "rev-parse", "HEAD:" + target["path"]], cwd=source, text=True).strip()
    assert target["git"] == blob == committed and target["sha256"] == digest(data), name
    assert not re.search(rb"\b(sorry|admit|sorryAx|native_decide|axiom)\b", data), name
    imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", data.decode(), re.M)
    assert imports and all(i == "Init" or i in records and records[i]["passed"] for i in imports), (name, imports)
    staged = output / (name + ".lean")
    staged.write_bytes(data)
    obj = output / (name + ".olean")
    argv = ["lean", "-j1", "--json", "-o", obj.name, staged.name]
    result = subprocess.run(argv, cwd=output, env=env, capture_output=True)
    (output / (name + ".stdout")).write_bytes(result.stdout)
    (output / (name + ".stderr")).write_bytes(result.stderr)
    events = [json.loads(line) for line in result.stdout.splitlines()]
    diagnostics = [m for m in events if m.get("severity") in {"error", "warning"}]
    axes = {}
    for message in events:
        value = message.get("data", "")
        no = re.fullmatch(r"'([^']+)' does not depend on any axioms", value)
        dep = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", value, re.S)
        if no:
            axes[no[1]] = []
        if dep:
            axes[dep[1]] = [v.strip() for v in dep[2].split(",")]
    accepted = (result.returncode == 0 and not diagnostics and not result.stderr and obj.is_file()
                and obj.stat().st_size > 0 and set(axes) == set(target["exports"])
                and all(set(vals) <= {"propext", "Classical.choice", "Quot.sound"} for vals in axes.values()))
    entry = dict(module=name, git=blob, source_sha256=digest(data), imports=imports, command=argv,
                 exit=result.returncode, stdout_sha256=digest(result.stdout), stderr_sha256=digest(result.stderr),
                 diagnostics=diagnostics, axioms=axes, passed=accepted,
                 object_bytes=obj.stat().st_size if obj.is_file() else 0,
                 object_sha256=digest(obj.read_bytes()) if obj.is_file() else None)
    records[name] = entry
    capture = dict(source=head, version=version, compiler=spec["compiler"], release_sha256=spec["release_sha256"],
                   records=records, fully_verified=accepted and len(records)==len(spec["modules"]))
    dump(output / "checker.json", capture)
    print("W51_SEPARATION_MODULE " + json.dumps(entry, sort_keys=True), flush=True)
    print("W51_SEPARATION_STDOUT " + name + " " + result.stdout.hex(), flush=True)
    print("W51_SEPARATION_STDERR " + name + " " + result.stderr.hex(), flush=True)
    if not accepted:
        raise SystemExit(1)
