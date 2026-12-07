"""Replay the terminal witnesses on their original graph matrices with stock Lean."""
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
OUT = Path("cycle-kernel").resolve()
OUT.mkdir(exist_ok=True)
LEAN = Path(sys.argv[1]).resolve()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "EndpointProgram": ("physical-replay", "7ad115b5657dca71de72146e454075ac72baf50b17da6f56efd2382959eee577"),
    "EndpointPlacement": ("physical-replay", "87f352b7a0b9743d19a3fa3f7bd94f44a0a56839b69dd8482b84e78ff20697a8"),
    "PreorderGraph": ("physical-replay", "4505cf430f830e2bab713bf577bf84a43aaf0cb9332a0b63f886b6a605dd7af5"),
    "InverseCycle": ("sixteen-at-leaves", "7098b1fa651554baa98d0a40c47dca85df91e94ccddb301a34c452138ddf8e38"),
    "UnseededPair": ("sixteen-at-leaves", "e69e595bed57abe441a87c4e7d9167ee3124de069b091aa7107c55330aba5cb8"),
}

def digest(content):
    return hashlib.sha256(content).hexdigest()

def verify(name, exports):
    source = OUT / (name + ".lean")
    obj = OUT / (name + ".olean")
    obj.unlink(missing_ok=True)
    command = [str(LEAN), "-j1", "-DwarningAsError=true", "-o", obj.name, source.name]
    start = time.monotonic()
    env = dict(os.environ, LEAN_PATH=str(OUT))
    try:
        proc = subprocess.run(command, cwd=OUT, env=env, capture_output=True, timeout=900)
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
assert "4.33.1" in VERSION and "819816b2" in VERSION
ok = True
for name, (where, sha) in MODULES.items():
    source = ROOT / where / (name + ".lean")
    content = source.read_bytes()
    assert digest(content) == sha
    shutil.copyfile(source, OUT / source.name)
    exports = re.findall(r"^#print axioms (\S+)$", content.decode(), re.M)
    ok = verify(name, exports) and ok

packed = base64.b64decode((ROOT/"sixteen-at-leaves/original-checks.zip.b64").read_bytes().strip(), validate=True)
assert digest(packed)=="b63f21fea0b369527b6b92190daaf76ecfd206f09caa13440037706820ff7530"
with zipfile.ZipFile(io.BytesIO(packed)) as archive:
    assert archive.testzip() is None
    member = next(m for m in archive.namelist() if m.rsplit("/",1)[-1]=="cases.json")
    cases = json.loads(archive.read(member))["cases"]
index = []
seen = {}
for case in cases:
    for closure in case["closures"]:
        rows, ring = closure["rows"],closure["ring"]
        assert len(ring)==len(set(ring))==16
        assert all(rows[v] & (1 << ring[(i+1)%16]) for i,v in enumerate(ring))
        bits = sum(row << (22*i) for i,row in enumerate(rows))
        code = sum(v << (5*i) for i,v in enumerate(ring))
        inverse = sum(i << (4*v) for i,v in enumerate(ring))
        key = (len(rows), bits, code, inverse)
        if key not in seen:
            seen[key]=len(seen)
        index.append({"distance":case["distance"],"example":seen[key]})
assert len(index) == 80
(OUT/"original-terminal-map.json").write_text(json.dumps(index)+"\n")
for start in range(0,len(seen),8):
    name = f"TerminalCases{start:02d}"
    lines = ["import InverseCycle", "namespace W402.GrowthProgram.TerminalCases", ""]
    exports = []
    for (size,bits,code,inverse), ident in list(seen.items())[start:start+8]:
        decl = f"case{ident:02d}"
        lines += [f"theorem {decl} : InverseCycle.verify ⟨{size}, {bits:#x}⟩ {code:#x} {inverse:#x} = true := by",
                  "  decide +kernel", f"#print axioms {decl}", ""]
        exports.append("W402.GrowthProgram.TerminalCases."+decl)
    lines.append("end W402.GrowthProgram.TerminalCases")
    (OUT/(name+".lean")).write_text("\n".join(lines)+"\n")
    if (OUT/"InverseCycle.olean").is_file():
        ok = verify(name,exports) and ok
    else:
        ok = False
sys.exit(0 if ok else 1)
