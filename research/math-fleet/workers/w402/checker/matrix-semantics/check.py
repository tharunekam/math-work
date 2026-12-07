"""Check the frozen 22-by-22 graph permutation proof and its five positive/negative physical pairs."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import time

here = Path("evidence/research/math-fleet/workers/w402/unseeded-pair/memo/positive-subgraphs/matrix-relabel/").resolve()
out = Path("result/matrix-relabel").resolve()
out.mkdir(parents=True, exist_ok=True)
lean = (Path(os.environ["W402_LEAN_BIN"])/"lean.exe").resolve()
env = dict(os.environ, LEAN_PATH=str(out))
version = subprocess.check_output([lean, "--version"], text=True).strip()
compiler = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
if compiler not in version or "4.33.1" not in version:
    raise ValueError(version)
digest = lambda raw: hashlib.sha256(raw).hexdigest()
manifest = json.loads((here / "encoding.json").read_bytes())
for name, expected in manifest["proofs"].items():
    raw=(here/(name+".lean")).read_bytes()
    if digest(raw)!=expected:
        raise ValueError("wrong verified source "+name)
    (out/(name+".lean")).write_bytes(raw)
records = {}
receipt = {"lean": version, "word_sha256": manifest["encoding"]["ordered_words_sha256"], "modules": records}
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
dependencies={"MatrixSwap":[],"OrientedCopy":[],"MatrixCopy":["MatrixSwap"],
              "MatrixBridge":["MatrixCopy","OrientedCopy"],"MatrixCalibration":["MatrixCopy"]}
for module,parents in dependencies.items():
    broken=[p for p in parents if not records[p]["passed"]]
    if broken:
        records[module]={"passed":False,"blocked_by":broken}
        write_receipt()
    else:
        check(module,manifest["expected_exports"][module],360)
if not all(record["passed"] for record in records.values()):
    raise SystemExit(1)
