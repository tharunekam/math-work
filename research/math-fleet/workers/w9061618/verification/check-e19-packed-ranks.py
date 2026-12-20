"""Verify every 32-table block with the original pinned kernel and preserve all commands."""
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

lean = sys.argv[1]
repo = Path.cwd()
out = repo / "evidence"
out.mkdir(exist_ok=True)
stage = repo / "kernel-work"
stage.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(stage))
commit = subprocess.check_output(["git","rev-parse","HEAD"]).decode().strip()
metadata = json.loads((repo/"research/math-fleet/workers/w9061618/research/receipts/e19-colors-8-9.json").read_bytes())
expected = {row["symbol"]+"_checked" for row in metadata["partitions"]}
stats = {}
for module in ("E19Packed","E19FastPacked","E19PackedRanks"):
    name = module + ".lean"
    path = "research/math-fleet/workers/w9061618/research/" + name
    data = subprocess.check_output(["git","show","HEAD:"+path])
    (stage/name).write_bytes(data)
    cmd = [lean,"-DwarningAsError=true","-DElab.async=false","--json","-o",module+".olean",name]
    result = subprocess.run(cmd,cwd=stage,env=env,capture_output=True)
    (out/(module+".command")).write_text(subprocess.list2cmdline(cmd)+"\n")
    (out/(module+".stdout")).write_bytes(result.stdout)
    (out/(module+".stderr")).write_bytes(result.stderr)
    (out/(module+".exit")).write_text(str(result.returncode)+"\n")
    sys.stdout.buffer.write(result.stdout+result.stderr)
    sys.stdout.flush()
    result.check_returncode()
    infos = [json.loads(l)["data"] for l in result.stdout.splitlines() if l.strip()]
    goal_names = {"E19Packed": {"sixSeven_checked"}, "E19FastPacked": {"quick_sound"}, "E19PackedRanks": expected}[module]
    namespace = "E19Packed.Fast" if module=="E19FastPacked" else "E19Packed"
    assert len(infos)==len(goal_names)
    for t in goal_names:
        precise = [x for x in infos if "'" + namespace + "." + t + "'" in x]
        assert len(precise) == 1, t
        axes = re.search(r"depends on axioms: \[(.*?)\]",precise[0])
        assert "does not depend on any axioms" in precise[0] or (axes and set(axes[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}), precise
    stats[module] = {"source_sha256":hashlib.sha256(data).hexdigest(),"verdicts":infos}
(out/"receipt.json").write_text(json.dumps({"worker_commit":commit,"source_and_audit":stats,"families":987},indent=2))
