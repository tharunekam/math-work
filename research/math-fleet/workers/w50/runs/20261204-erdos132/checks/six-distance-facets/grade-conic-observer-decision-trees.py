"""Kernel-grade all generated full conic observer decision trees and their parameter leaves in a shard."""
from pathlib import Path
from hashlib import sha256
import json, os, re, shutil, subprocess, sys
pack,generated,work,receipt=map(lambda x:Path(x).resolve(),sys.argv[1:]);finite=pack.parents[1]/"finite"
work.mkdir(parents=True,exist_ok=True);receipt.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
manifest=json.loads((generated/"trace-manifest.json").read_text())
sources=["ReflectedSparseCore","ReflectedGramCore","GramConsequenceTrace","PositiveGramPacket","PhysicalConicGramCore","PhysicalConicParameterCore","PhysicalConicPackets","RealRootCoverCore","PhysicalConicCoordinateCore","PhysicalConicCoordinatePackets","ConicObserverPolynomials","ConicPolynomialReduction","ConicObserverForestCore","ConicObserverPruningInputs","ConicObserverDecisionTree"]
stages=[next(p for p in [pack/(n+".lean"),finite/(n+".lean")] if p.is_file()) for n in sources]+sorted(generated.glob("ConicObserverTree*.lean"))
assert len(stages)==len(manifest)+len(sources)
for item in manifest:
    source=generated/(item["module"]+".lean")
    assert sha256(source.read_bytes()).hexdigest()==item["sha256"]
record={"revision":subprocess.check_output(["git","-C",str(pack),"rev-parse","HEAD"],text=True).strip(),"lean":version,"modules":{}}
for src in stages:
    name=src.stem;raw=src.read_bytes();(work/src.name).write_bytes(raw)
    cmd=["lean","-j1","-s","65536","-M","5100","-o",name+".olean",name+".lean"]
    p=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    txt=p.stdout.decode("utf8",errors="replace").replace("\r\n","\n");(receipt/(name+".log")).write_bytes(p.stdout)
    keys={s.split()[2] for s in raw.decode().splitlines() if s.startswith("#print axioms ")}
    ax={k:[v.strip() for v in qs.split(",") if v.strip()] for k,qs in re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",txt,re.M)}
    good=p.returncode==0 and keys<=set(ax) and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in ax.values()) and "sorryAx" not in txt and "warning:" not in txt
    info={"command":cmd,"source_sha256":sha256(raw).hexdigest(),"stdout_sha256":sha256(p.stdout).hexdigest(),"exit":p.returncode,"axioms":ax,"passed":good};record["modules"][name]=info
    if good:
        obj=work/(name+".olean");info["olean_sha256"]=sha256(obj.read_bytes()).hexdigest();shutil.copyfile(obj,receipt/obj.name)
    (receipt/"receipt.json").write_text(json.dumps(record,indent=2)+"\n");print(name,p.returncode,txt,flush=True)
    if not good:sys.exit(1)
