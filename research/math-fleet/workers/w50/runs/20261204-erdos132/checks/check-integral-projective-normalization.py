"""Replay a disjoint family of ten-row projective Gram pages with the stock Lean kernel."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
run = root / "research/math-fleet/workers/w50/runs/20261204-erdos132/"
stage = root / "kernel"
stage.mkdir(exist_ok=True)
results = root / "results"
results.mkdir(exist_ok=True)
pages = sorted((run / "certificates/nine-projection").glob("IntegralProjectionPage*.lean"))
assert len(pages) == 32
shard = int(sys.argv[1])
modules = [run / "finite" / (name+".lean") for name in ("ReflectedSparseCore","ReflectedGramCore")]
modules += [run / "certificates/nine-projective/NineSpectrumCore.lean",
            run / "certificates/nine-anchor-charts/IntegralAnchor.lean",
            run / "certificates/nine-projection/IntegralProjection.lean"]
modules += pages
env = dict(os.environ, LEAN_PATH=str(stage))
receipt = {"commit":os.environ["GITHUB_SHA"],"version":subprocess.check_output(["lean","--version"],text=True).strip(),
           "shard":shard, "modules":{}}
for source in modules:
    target = stage / source.name
    shutil.copyfile(source,target)
    name = source.stem
    command = ["lean","-j1","-o",name+".olean",source.name]
    print("+ "+" ".join(command),flush=True)
    proc = subprocess.run(command,env=env,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = proc.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
    print(log,flush=True)
    (results/(name+".log")).write_text(log,encoding="utf-8")
    ids = re.findall(r"theorem (row[0-9]+_checked) ",source.read_text(encoding="utf-8"))
    audits = {decl.split(".")[-1]:[name.strip() for name in axioms.split(",") if name.strip()]
              for decl,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
    acceptable = (proc.returncode == 0 and "sorryAx" not in log and (not ids or set(ids)==set(audits))
                  and all(set(names)<={"propext","Quot.sound","Classical.choice"} for names in audits.values()))
    receipt["modules"][name] = {"command":command,"exit":proc.returncode,
      "source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"axioms":audits,"accepted":acceptable}
    (results/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    if not acceptable:
        sys.exit(1)
    (stage/(name+".olean")).unlink() if ids else None
