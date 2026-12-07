"""Check the frozen certificate intervals using the original 4.33.1 kernel."""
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
out = Path("result/ground").resolve()
out.mkdir(parents=True, exist_ok=True)
lean = Path(os.environ["W402_LEAN"]).resolve()
env = dict(os.environ, LEAN_PATH=str(out))
version = subprocess.check_output([lean, "--version"], text=True).strip()
compiler = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
if compiler not in version or "4.33.1" not in version:
    raise ValueError(version)
digest = lambda raw: hashlib.sha256(raw).hexdigest()
manifest = json.loads((here / "source-map.json").read_bytes())
subprocess.run(["node", here / "reproduce.mjs", out], check=True)
for module in ("BlockCore", "BlockConstants", "BlockCoverage", "Calibration"):
    shutil.copyfile(here / (module+".lean"), out / (module+".lean"))
records = {}
receipt = {"lean": version, "candidate_sha256": manifest["source_sha256"], "modules": records}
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
for name,exports in [("BlockCore",[]),("BlockConstants",[]),("BlockCoverage",[]),("Calibration",["W402.BlockNumbers.unit0","W402.BlockNumbers.unit1"])]:
    if not check(name,exports,900):
        raise SystemExit(1)
# Keep the earliest G1 evidence even if a larger interval exhausts its time.
start = time.monotonic()
all_intervals = list(enumerate(manifest["intervals"]))
all_intervals.sort(key=lambda pair:(pair[1]["nodes"],pair[0]))
for number,row in all_intervals:
    remaining = int(16200-(time.monotonic()-start))
    if remaining < 30:
        raise SystemExit("global measurement window reached")
    if not check("Interval"+str(number).zfill(3),["W402.BlockNumbers."+row["declaration"]],min(1800,remaining)):
        raise SystemExit(1)
# Independent module import checks the complete set of generated objects.
imports = ["import Interval"+str(i).zfill(3) for i in range(len(all_intervals))]
coverage = ["namespace W402.BlockNumbers","open W402.BlockData","theorem all_ground : Covered (test current) 0 1063 :="]
pairs = [(i,i+1,"p"+str(i)) for i in range(len(all_intervals))]
while len(pairs)>1:
    nxt = []
    for k in range(0,len(pairs),2):
        a = pairs[k]
        if k+1==len(pairs):
            nxt.append(a)
        else:
            b=pairs[k+1]
            nxt.append((a[0],b[1],"(join "+a[2]+" "+b[2]+")"))
    pairs=nxt
coverage.extend(["  "+pairs[0][2],"#print axioms all_ground","end W402.BlockNumbers"])
(out/"Complete.lean").write_text("\n".join(imports+[""]+coverage)+"\n")
if not check("Complete",["W402.BlockNumbers.all_ground"],600):
    raise SystemExit(1)
