"""Compile the original graph programs, swap reductions, rooted ball implications and 19-vertex witness."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import time
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(sys.argv[2]).resolve()
OUT.mkdir(exist_ok=True)
LEAN = Path(sys.argv[1]).resolve()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def digest(content):
    return hashlib.sha256(content).hexdigest()

def verify(name, exports, timeout_seconds=900):
    source = OUT / (name + ".lean")
    obj = OUT / (name + ".olean")
    obj.unlink(missing_ok=True)
    command = [str(LEAN), "-j1", "-DwarningAsError=true", "-o", obj.name, source.name]
    start = time.monotonic()
    env = dict(os.environ, LEAN_PATH=str(OUT) + os.pathsep + os.environ.get("LEAN_PATH", ""))
    try:
        proc = subprocess.run(command, cwd=OUT, env=env, capture_output=True, timeout=timeout_seconds)
        status, stdout, stderr = proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as timeout:
        status, stdout, stderr = 124, timeout.stdout or b"", timeout.stderr or b""
    (OUT / (name + ".stdout")).write_bytes(stdout)
    (OUT / (name + ".stderr")).write_bytes(stderr)
    found = {}
    for line in stdout.decode().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]", line)
        if match:
            found[match[1]] = sorted(x.strip() for x in match[2].split(",") if x.strip())
        match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if match:
            found[match[1]] = []
    payload = obj.read_bytes() if obj.is_file() else b""
    intact = False
    if len(payload) > 96:
        begin, end = struct.unpack_from("<QQ", payload, 80)
        intact = end - begin + 56 == len(payload)
    passed = (status == 0 and intact and set(found) == set(exports)
              and all(set(xs) <= STANDARD for xs in found.values()))
    record = dict(version=VERSION, commit=os.getenv("GITHUB_SHA"), source=digest(source.read_bytes()),
                  command=command, seconds=round(time.monotonic()-start,3), exit=status,
                  reports=found, object=digest(payload) if intact else None, passed=passed)
    (OUT / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    print(name, status, len(found), "passed" if passed else "failed", flush=True)
    return passed

VERSION = subprocess.check_output([LEAN, "--version"], text=True).strip()
assert "4.33.1" in VERSION and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in VERSION
manifest = json.loads((ROOT / "local-balls/kernel-inputs.json").read_text())
verdicts = {}
for name, spec in manifest.items():
    content = (ROOT / spec["path"]).read_bytes()
    assert digest(content) == spec["sha256"]
    (OUT / (name+".lean")).write_bytes(content)
    if any(not verdicts[dep] for dep in spec["imports"] if dep in verdicts):
        verdicts[name] = False
        print(name, "blocked by a failed dependency", flush=True)
    else:
        verdicts[name] = verify(name, spec["exports"], spec.get("timeout_seconds", 900))
(OUT/"all-modules.json").write_text(json.dumps(verdicts,indent=2) + "\n")
sys.exit(0 if all(verdicts.values()) else 1)
