"""Rebuild the complete finite matching-leave proof with pinned Lean and no Mathlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser()
parser.add_argument("--lean", default="lean")
parser.add_argument("--source-dir", action="append", type=Path, default=[])
parser.add_argument("--work-dir", type=Path)
parser.add_argument("--receipt", required=True, type=Path)
parser.add_argument("--memory-objects", action="store_true",
                    help="Use Linux anonymous memory for freshly compiled module files.")
args = parser.parse_args()
here = Path(__file__).resolve().parent
lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.33.1," not in version:
    raise ValueError(f"Expected Lean 4.33.1, found {version}")

if args.source_dir:
    mapping = {path.stem: path.resolve() for d in reversed(args.source_dir)
               for path in d.glob("*.lean")}
else:
    packet = here.parents[1]
    root = packet.parents[3]
    mapping = {name: root/path for name, path in
               json.loads((packet/"factor-h2/turan/modules.json").read_text()).items()}
    mapping.update({p.stem:p for p in here.glob("*.lean")})

order = []
active = set()
def visit(name):
    if name in order or name in {"Init", "Std", "Lean"}:
        return
    if name in active:
        raise ValueError(f"Cyclic dependency at {name}")
    active.add(name)
    for imported in re.findall(r"^import ([\w.]+)$", mapping[name].read_text(), re.M):
        visit(imported)
    active.remove(name)
    order.append(name)

visit("MatchingComplete")
allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = (here/"matching-complete-audit.lean").read_text()
expected = {n for n in re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)}
records = []
memory = []
with tempfile.TemporaryDirectory(dir=args.work_dir) as tmp:
    build = Path(tmp)
    env = {**os.environ, "LEAN_PATH":str(build)}
    def run(argv, source=None):
        for attempt in range(12):
            if args.memory_objects:
                while shutil.disk_usage(build).free < 3*1024*1024:
                    time.sleep(3)
            proc = subprocess.run([lean,"-j1",*argv],cwd=build,env=env,input=source,
                                  text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            produced = build/argv[1] if argv[0]=="-o" else None
            complete = (produced is None or (produced.exists() and produced.stat().st_size>=64))
            if complete and proc.returncode not in {-9,-7} and "No space left" not in proc.stdout:
                break
            if attempt < 11:
                print(f"Transient interrupted compile {argv!r}, exit {proc.returncode}; retrying",flush=True)
                time.sleep(4)
        if not complete or proc.returncode or re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:",proc.stdout):
            raise RuntimeError(f'{argv!r}: Lean exit {proc.returncode}\n{proc.stdout}')
        found = {a.strip() for line in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",proc.stdout)
                 for a in line.split(",") if a.strip()}
        if not found <= allowed:
            raise ValueError(f"Unexpected axioms: {sorted(found-allowed)}")
        return proc.stdout, sorted(found)
    for name in order:
        src = mapping[name].read_bytes()
        local = build/(name+".lean")
        obj = build/(name+".olean")
        if args.memory_objects:
            os.link(mapping[name].resolve(), local)
            fd = os.memfd_create(name)
            memory.append(fd)
            obj.symlink_to(f"/proc/{os.getpid()}/fd/{fd}")
        else:
            local.write_bytes(src)
        log, axioms = run(["-o",obj.name,local.name])
        if args.memory_objects and not obj.is_symlink():
            data = obj.read_bytes()
            os.ftruncate(fd,0)
            os.pwrite(fd,data,0)
            obj.unlink()
            obj.symlink_to(f"/proc/{os.getpid()}/fd/{fd}")
        records.append({"module":name,"source_sha256":hashlib.sha256(src).hexdigest(),"axioms":axioms})
        print(f"{name} passed",flush=True)
    log, axioms = run(["--stdin"],audit)
    imported = set(re.findall(r"'([\w.]+)' (?:depends on axioms|does not depend)",log))
    if imported != expected:
        raise ValueError(f"Fresh reimport declarations differ: {imported ^ expected}")
    args.receipt.write_text(json.dumps({"lean":version,"clean_modules":records,
        "reimport":log,"allowed_axioms":sorted(allowed),"reported_axioms":axioms,
        "theorem":"Ramsey552.MatchingComplete.excluded"},indent=2)+"\n")
    print(log,end="")
