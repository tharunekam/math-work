"""Check the source-hashed proof closure of one geometric theorem group."""
from pathlib import Path
from urllib.request import urlopen, Request
import sys, os, json, hashlib, re, subprocess, time
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
group=sys.argv[2]
goals={"five":["PentagonalOrbit","PentagonalLeaf"]}[group]
sources=json.loads((here/"native-inputs.json").read_text(encoding="utf-8"))
env=dict(os.environ)
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
version=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:raise RuntimeError(version)
report={"head":os.environ["GITHUB_SHA"],"group":group,"version":version,"modules":[]}
done=set()
def read_pinned(row):
    url="https://raw.githubusercontent.com/tharunekam/math-work/"+(os.environ["GITHUB_SHA"] if row["ref"]=="RUN" else row["ref"])+"/"+row["path"]
    for j in range(4):
        try:
            with urlopen(Request(url,headers={"User-Agent":"w50-proof-verifier"}),timeout=75) as reply:
                data=reply.read()
            break
        except OSError:
            if j==3:raise
            time.sleep(2**j)
    if hashlib.sha256(data).hexdigest()!=row["sha256"]:raise RuntimeError(("source digest",row))
    return data
def build(name):
    if name in done:return
    row=sources[name];content=read_pinned(row);text=content.decode("utf-8")
    imports=re.findall(r"^(?:public )?import ([A-Za-z_0-9.]+)",text,re.M)
    for imp in imports:
        if imp.split(".")[0] not in {"Mathlib","Lean","Init","Std","Batteries","Aesop","Qq"}:
            if imp not in sources:raise RuntimeError((name,"unexpected import",imp))
            build(imp)
    (out/(name+".lean")).write_bytes(content)
    cmd=["lean","-j1","-o",name+".olean",name+".lean"]
    proc=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=proc.stdout.decode("utf-8");print(name,log,flush=True)
    required=set(re.findall(r"^#print axioms ([A-Za-z0-9_.]+)",text,re.M))
    audit=dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log))
    bad={s.strip() for group in audit.values() for s in group.split(",") if s.strip()}-{"propext","Classical.choice","Quot.sound"}
    clean=proc.returncode==0 and required<=audit.keys() and not bad and "uses 'sorry'" not in log
    step={"name":name,**row,"imports":imports,"command":cmd,"stdout":log,"exit":proc.returncode,"reports":audit,"clean":clean}
    if clean:step["olean_sha256"]=hashlib.sha256((out/(name+".olean")).read_bytes()).hexdigest()
    report["modules"].append(step)
    (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    if not clean:raise SystemExit(1)
    done.add(name)
for goal in goals:build(goal)
if not set(goals)<=done:raise RuntimeError("missing geometric endpoint")
