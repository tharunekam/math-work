"""Replay the exact packed-label proof declarations on the original Lean 4.33.1 kernel."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import time

here = Path(__file__).resolve().parent
out = Path("result/degree-labels").resolve()
out.mkdir(parents=True, exist_ok=True)
lean = Path(os.environ["W402_LEAN"]).resolve()
env = dict(os.environ, LEAN_PATH=str(out))
version = subprocess.check_output([lean, "--version"], text=True).strip()
compiler = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
if compiler not in version or "4.33.1" not in version:
    raise ValueError(version)
digest = lambda raw: hashlib.sha256(raw).hexdigest()
manifest = json.loads((here / "source-map.json").read_bytes())
candidate = (here.parent / "candidate.lean").read_bytes()
if len(candidate) != manifest["candidate_bytes"] or digest(candidate) != manifest["candidate_sha256"]:
    raise ValueError("registered candidate fingerprint")
graph_source = (here / "GraphCore.lean").read_text(encoding="utf-8")
declarations = re.findall(r"^(?:def|structure) [\s\S]*?(?=\n\n)", graph_source, re.MULTILINE)
seen = [[decl.splitlines()[0], digest(decl.encode())] for decl in declarations]
if seen != manifest["core_declarations"] or any(decl.encode() not in candidate for decl in declarations):
    raise ValueError("a graph definition differs from the single-file theorem")
lemma = graph_source.split("theorem member_unionMasks", 1)[1].split("\n\nend W402.EndpointMasks", 1)[0]
lemma = ("theorem member_unionMasks"+lemma).encode()
if digest(lemma) != manifest["member_unionMasks_sha256"] or lemma not in candidate:
    raise ValueError("the bit-membership lemma differs from the registered candidate")
for module in ("ParallelDegrees", "PackedDegreeFlags", "ParallelLabels"):
    text = (here / (module+".lean")).read_text(encoding="utf-8")
    text = re.sub(r"^import [^\n]*\n|^#print axioms[^\n]*\n", "", text, flags=re.MULTILINE).strip()
    if text.encode() not in candidate:
        raise ValueError("the registered theorem uses different "+module+" declarations")
for module, record in manifest["modules"].items():
    source = (here / (module+".lean")).read_bytes()
    if len(source) != record["bytes"] or digest(source) != record["sha256"]:
        raise ValueError(module+" does not match its frozen source")
    (out / (module+".lean")).write_bytes(source)
records = {}
receipt = {"lean": version, "candidate_sha256": manifest["candidate_sha256"], "modules": records}
allowed = {"propext", "Classical.choice", "Quot.sound"}
def write_receipt():
    target = out / "receipt.json"
    temp = target.with_suffix(".tmp")
    temp.write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    temp.replace(target)
def check(module, exports, timeout):
    src, obj = (out/(module+ext) for ext in (".lean", ".olean"))
    obj.unlink(missing_ok=True)
    command = [str(lean), "-j1", "-DwarningAsError=true", "--root="+str(out), "-o", str(obj), str(src)]
    started = time.monotonic()
    try:
        p = subprocess.run(command, cwd=out, env=env, capture_output=True, timeout=timeout)
        stdout, stderr, code = p.stdout, p.stderr, p.returncode
    except subprocess.TimeoutExpired as err:
        stdout, stderr, code = err.stdout or b"", err.stderr or b"", 124
    elapsed = round(time.monotonic()-started, 3)
    for suffix, raw in [(".stdout", stdout), (".stderr", stderr)]:
        (out/(module+suffix)).write_bytes(raw)
    log = stdout.decode("utf-8", "replace")
    reports = {}
    for export in exports:
        pat = r"'"+re.escape(export)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        match = re.search(pat, log)
        reports[export] = None if match is None else sorted(x.strip() for x in (match.group(1) or "").split(",") if x.strip())
    raw = obj.read_bytes() if obj.is_file() else b""
    complete = len(raw)>=104 and len(raw)==struct.unpack_from("<Q",raw,88)[0]-struct.unpack_from("<Q",raw,80)[0]+56
    passed = code==0 and complete and not stderr and all(ax is not None and set(ax)<=allowed for ax in reports.values())
    records[module] = {"command":command, "source_sha256":digest(src.read_bytes()), "exit":code, "wall_seconds":elapsed, "olean_sha256":digest(raw) if raw else None, "olean_complete":complete, "stdout_sha256":digest(stdout), "stderr_sha256":digest(stderr), "axioms":reports, "passed":passed}
    print(module, code, elapsed, "passed" if passed else "incomplete", flush=True)
    print(log, stderr.decode("utf-8","replace"), sep="", flush=True)
    write_receipt()
    return passed
dependencies = {"GraphCore": [], "ParallelDegrees": [], "PackedDegreeFlags": ["GraphCore"],
                "ParallelLabels": ["PackedDegreeFlags", "ParallelDegrees"],
                "DegreeCalibration": ["ParallelLabels"]}
for module, required in dependencies.items():
    if any(not records[parent]["passed"] for parent in required):
        records[module] = {"passed": False, "blocked_by": [p for p in required if not records[p]["passed"]]}
        write_receipt()
        continue
    check(module, manifest["modules"][module]["exports"], 240)
if not all(record["passed"] for record in records.values()):
    raise SystemExit(1)
