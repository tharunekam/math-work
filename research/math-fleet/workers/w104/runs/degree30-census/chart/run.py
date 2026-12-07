"""Verify the arithmetic chart using the ordinary Lean kernel and preserve the import graph."""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json,os,re,subprocess,sys

workspace=Path(os.environ["GITHUB_WORKSPACE"])
source=workspace/"degree30-chart"
out=workspace/"results"
data=workspace/"keys"
out.mkdir(parents=True,exist_ok=True)
packet=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-I",str(packet.parent/"candidates.py"),str(data)],check=True)
subprocess.run([sys.executable,"-I",str(packet/"make.py"),str(data),str(source)],check=True)
env=dict(os.environ,LEAN_PATH=str(source))
files={p.stem:p for p in source.glob("*.lean")}
graph={k:[l.split()[1] for l in p.read_text().splitlines() if l.startswith("import ") and l.split()[1] in files] for k,p in files.items()}
sorter=TopologicalSorter(graph);sorter.prepare()
good=set()
records={}
def checked(m):
    p=files[m]
    obj=p.with_suffix(".olean")
    cmd=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",obj.name,p.name]
    child=subprocess.run(cmd,cwd=source,env=env,capture_output=True,text=True)
    log=child.stdout+child.stderr
    (out/(m+".log")).write_text(log)
    yes=child.returncode==0 and obj.is_file() and not any(k in log for k in ["error:","warning:","sorryAx"])
    if m=="Degree30Chart":
        matches=re.findall(r"(?m)^'MathFleet\.W104\.Degree30Chart\.all_seeds' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
        names=[a.strip() for a in matches[0].split(",") if a.strip()] if len(matches)==1 else []
        yes=yes and len(matches)==1 and len(names)==len(set(names)) and set(names)<={"propext","Classical.choice","Quot.sound"}
    record=dict(accepted=bool(yes),exit_code=child.returncode,source_sha256=sha256(p.read_bytes()).hexdigest())
    if yes: record["olean_sha256"]=sha256(obj.read_bytes()).hexdigest()
    if not yes: print(m,log,flush=True)
    return m,record
while sorter.is_active():
    ready=list(sorter.get_ready())
    with ThreadPoolExecutor(max_workers=int(os.environ.get("CHART30_JOBS","3"))) as pool:
        for m,result in pool.map(checked,ready):
            records[m]=result
            if result["accepted"]: good.add(m)
    print("confirmed",len(good),"/",len(files),flush=True)
    if any(m not in good for m in ready): break
    sorter.done(*ready)
accepted=len(good)==len(files) and "Degree30Chart" in good
(out/"chart30-verdict.json").write_text(json.dumps(dict(accepted=accepted,
    source_commit=os.environ["GITHUB_SHA"],lean=subprocess.check_output(["lean","--version"],text=True).strip(),
    rows=688149,records=records),indent=2)+"\n")
sys.exit(0 if accepted else 1)
