from hashlib import sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys

project, work, receipts = [Path(p).resolve() for p in sys.argv[1:]]
packet = Path(__file__).resolve().parent
run_root=packet.parents[1]
source={"packet":packet,"finite":run_root/"finite","lines":run_root/"lines","statement":run_root/"certificates/rotation-divisibility/prime-power-grade/inputs"}
targets = ["UncappedSevenPhysicalEndgame","UncappedSevenPhysical","UncappedEightPhysical","UncappedSparsePalette","UncappedHeavyGeometry"]
modules = []
visited = set()
def plan(name):
    if name in visited:
        return
    where = next(((kind,folder / (name + ".lean")) for kind,folder in source.items()
                  if (folder / (name + ".lean")).is_file()),None)
    if where is None:
        raise FileNotFoundError("missing in-scope theorem source " + name)
    visited.add(name)
    kind,path = where
    parents = []
    for match in re.finditer(r"^(?:(?:public|private|meta) )*import (.+)$",path.read_text("utf-8"),re.M):
        for child in match.group(1).split("--",1)[0].strip().split():
            if child.split(".")[0] in {"Init","Lean","Std","Mathlib","Aesop","Batteries","FormalConjectures","Qq"}:
                continue
            plan(child)
            if child not in parents:
                parents.append(child)
    modules.append([name,kind,parents])
for target in targets:
    plan(target)
print("Exact dependency closure:",len(modules),flush=True)
work.mkdir(parents=True,exist_ok=True)
receipts.mkdir(parents=True,exist_ok=True)
def git(directory,*args):
    return subprocess.check_output(["git","-C",str(directory),*args],text=True).strip()
version=subprocess.check_output(["lean","--version"],text=True).strip()
formal=git(project,"rev-parse","HEAD")
mathlib=git(project/".lake/packages/mathlib","rev-parse","HEAD")
assert formal=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and mathlib=="0df444a360eaa60ab8c11dca51a86af692955474"
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",*sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])),LEAN_NUM_THREADS="1")
record={"revision":git(packet,"rev-parse","HEAD"),"lean":version,"formal":formal,"mathlib":mathlib,"modules":{}}
for name,kind,parents in modules:
    path=source[kind]/(name+".lean")
    raw=path.read_bytes()
    blob=git(source[kind],"rev-parse","HEAD:./"+path.name)
    blocked=[m for m in parents if not record["modules"][m]["accepted"]]
    if blocked:
        record["modules"][name]={"accepted":False,"blocked":blocked,"source_blob":blob}
    else:
        rel=Path(*name.split("."));leanfile=rel.with_suffix(".lean");objfile=rel.with_suffix(".olean")
        (work/leanfile).parent.mkdir(exist_ok=True,parents=True)
        (work/leanfile).write_bytes(raw)
        if kind=="statement": assert blob=="dbd51d6176978b2a6a89be618e5deb0843295f57"
        cmd=["lean","-j1","-s","32768","-M","5600","-o",str(objfile),str(leanfile)]
        run=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (receipts/(name+".log")).write_bytes(run.stdout)
        log=run.stdout.decode(errors="replace").replace("\r\n","\n")
        expected={q.split()[2] for q in raw.decode().splitlines() if q.startswith("#print axioms ")}
        ax={k:[x.strip() for x in s.split(",") if x.strip()] for k,s in re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)}
        ok=run.returncode==0 and expected<=set(ax) and all(set(x)<={"propext","Classical.choice","Quot.sound"} for x in ax.values()) and (kind=="statement" or "warning:" not in log) and "sorryAx" not in log
        info={"command":cmd,"source_blob":blob,"source_sha256":sha256(raw).hexdigest(),"stdout_sha256":sha256(run.stdout).hexdigest(),"exit":run.returncode,"axioms":ax,"accepted":ok}
        record["modules"][name]=info
        if ok:
            obj=work/objfile;info["olean_sha256"]=sha256(obj.read_bytes()).hexdigest()
            for f in obj.parent.glob(obj.stem+".*"):
                if f.suffix!=".lean":shutil.copyfile(f,receipts/f.name)
        print(name,run.returncode,log,flush=True)
    (receipts/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
if not all(record["modules"][n]["accepted"] for n in targets):
    raise SystemExit(1)
