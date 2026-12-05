"""Replay the current W249 lemma graph on pinned Lean; keep full per-module receipts."""
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path.cwd()
work = root / "work"
worker = Path("research/math-fleet/workers/w249")
formal = root / "formal"
modules = root / "mods"
out = root / "rounds" / sys.argv[1]
out.mkdir(parents=True, exist_ok=True)
branch = "research/math-fleet/w249"
ref = "refs/remotes/origin/" + branch
subprocess.run(["git", "-C", str(work), "fetch", "--depth=1", "origin",
                "+refs/heads/" + branch + ":" + ref], check=True)
revision = subprocess.check_output(["git","-C",str(work),"rev-parse",ref],text=True).strip()
tree = subprocess.check_output(["git","-C",str(work),"rev-parse",ref+":"+str(worker/"lemmas")],text=True).strip()
(out/"revision.txt").write_text(revision+"\n"+tree+"\n")
paths = subprocess.check_output(["git","-C",str(work),"ls-tree","-r","--name-only",ref,
                                "--",str(worker/"lemmas")],text=True).splitlines()
sources = {}
for filename in paths:
    path = Path(filename)
    if path.suffix == ".lean":
        if path.stem in sources:
            raise ValueError("duplicate module: "+path.stem)
        sources[path.stem] = subprocess.check_output(["git","-C",str(work),"show",ref+":"+filename])
imports = {}
for name,data in sources.items():
    names = re.findall(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)",data.decode(),re.M)
    imports[name] = set(names) & sources.keys()
lake_paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=formal,text=True).strip()
search_paths=[str(modules)]+[str((formal/x).resolve()) for x in lake_paths.split(os.pathsep) if x]
env=dict(os.environ, LEAN_PATH=os.pathsep.join(search_paths),LEAN_NUM_THREADS="1")
previous = {}
prior = root / "rounds" / str(int(sys.argv[1])-1) / "status.json"
if prior.exists():
    previous=json.loads(prior.read_text())
status = {}
for name in graphlib.TopologicalSorter(imports).static_order():
    data = sources[name]
    digest = hashlib.sha256(data).hexdigest()
    dep_digests = {n:status[n]["input_sha256"] for n in sorted(imports[name])}
    input_digest = hashlib.sha256((digest+json.dumps(dep_digests,sort_keys=True)).encode()).hexdigest()
    entry = {"source_sha256":digest,"input_sha256":input_digest,
             "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
    status[name]=entry
    blocked = sorted(n for n in imports[name] if status[n]["result"]!="passed")
    if blocked:
        entry.update(result="blocked",dependencies=blocked)
    elif (previous.get(name,{}).get("input_sha256")==input_digest and
          previous.get(name,{}).get("result")=="passed" and (modules/(name+".olean")).is_file()):
        entry.update(result="passed",reused_from=int(sys.argv[1])-1)
    else:
        src=modules/(name+".lean")
        artifact=modules/(name+".olean")
        src.write_bytes(data)
        artifact.unlink(missing_ok=True)
        cmd=["lean","-j1","-o",str(artifact),str(src)]
        with (out/(name+".log")).open("wb") as log:
            run=subprocess.run(cmd,cwd=modules,env=env,stdout=log,stderr=subprocess.STDOUT)
        log_text=(out/(name+".log")).read_text(errors="replace")
        ok=run.returncode==0 and "declaration uses `sorry`" not in log_text
        entry.update(result="passed" if ok else "failed",exit_code=run.returncode,command=cmd)
        if not ok:
            artifact.unlink(missing_ok=True)
            print(log_text[:9000],flush=True)
    print(name,entry["result"],flush=True)
    (out/"status.json").write_text(json.dumps(status,indent=2)+"\n")
result = "passed" if status and all(x["result"]=="passed" for x in status.values()) else "failed"
(out/"result.txt").write_text(result+"\n")
print("Revision",revision,"result",result,flush=True)
with open(os.environ["GITHUB_OUTPUT"],"a") as output:
    print("result="+result,file=output)
