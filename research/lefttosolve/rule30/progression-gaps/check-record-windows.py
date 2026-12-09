"""Rebuild the two immutable singleton-front source trees and the four bridge declarations."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

central, worker, report = (Path(arg).resolve() for arg in sys.argv[1:])
wdir = worker / "research/math-fleet/workers/w383"
cdir = central / "research/lefttosolve/rule30"
window = cdir / "progression-gaps/RecordWindows.lean"
front = wdir / "temporal-dyadic/edges/record-frontier/FrontierDebt.lean"
progress = cdir / "progression-gaps/ProgressionGaps.lean"
registry = {}
order = []
by_root = {}
for root in (wdir, cdir):
    names = {}
    for file in root.rglob("*.lean"):
        names.setdefault(file.stem, []).append(file)
    by_root[root] = names

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def import_path(name, source, root):
    local = source.with_name(name + ".lean")
    if local.exists():
        return local
    if name in registry:
        return registry[name]
    options = by_root[root].get(name, [])
    if not options:
        raise RuntimeError(f"Missing source for {name} imported by {source.relative_to(root)}")
    def rank(f):
        shared = Path(os.path.commonpath([source.parent, f.parent]))
        return (len(shared.parts), -len(f.parts))
    best = max(map(rank, options))
    nearest = [f for f in options if rank(f) == best]
    if len({digest(f) for f in nearest}) != 1:
        raise RuntimeError(f"Ambiguous sources for {name}: {nearest}")
    return min(nearest)

def visit(source, root):
    existing = registry.get(source.stem)
    if existing is not None:
        if digest(existing) != digest(source):
            raise RuntimeError(f"Distinct source files named {source.stem}: {source} / {existing}")
        return
    registry[source.stem] = source
    for line in source.read_text().splitlines():
        match = re.fullmatch(r"(?:public )?import ([\w.]+)(?:\s*--.*)?", line.strip())
        if not match:
            continue
        mod = match.group(1)
        if mod == "Init" or mod.startswith(("Init.", "Lean.", "Std.")):
            continue
        dep = import_path(mod, source, root)
        visit(dep, root)
    order.append(source)

visit(front, wdir)
visit(progress, cdir)
visit(window, cdir)
lean = os.environ.get("LEAN", "lean")
compiler = subprocess.check_output([lean, "--version"], text=True).strip()
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in compiler:
    raise RuntimeError(compiler)
rows = []
accepted = {"propext", "Classical.choice", "Quot.sound"}
plan = [{"module":f.stem,"sha256":digest(f)} for f in order]
report.parent.mkdir(parents=True, exist_ok=True)
def save(exit_code):
    report.write_text(json.dumps({"compiler":compiler,"exit":exit_code,"plan":plan,"modules":rows},indent=2)+"\n")
save(None)
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    env = dict(os.environ, LEAN_PATH=str(work))
    for source in order:
        staged = work / source.name
        staged.write_bytes(source.read_bytes())
        start = time.monotonic()
        command = [lean,"-j1","-DElab.async=false","-DwarningAsError=true","--root="+str(work),
                   "-o",str(work/(source.stem+".olean")),str(staged)]
        run = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        rows.append({"module":source.stem,"sha256":digest(staged),"exit":run.returncode,
                     "seconds":round(time.monotonic()-start,3),"stdout":run.stdout})
        print(source.stem,run.returncode,run.stdout,flush=True)
        save(run.returncode if run.returncode else None)
        if run.returncode:
            sys.exit(run.returncode)
        for group in re.findall(r"depends on axioms: \[([^\]]*)\]",run.stdout):
            if set(group.split(", ")) - accepted:
                raise RuntimeError(f"Unexpected axiom in {source.stem}: {group}")
    for theorem in ("same_record", "returned_length", "interval", "interval_offsets"):
        if f"'Rule30RecordWindows.{theorem}'" not in rows[-1]["stdout"]:
            raise RuntimeError(f"No audit output for {theorem}")
save(0)
