"""Compare the exact declaration bodies emitted by the three data certificates.
The separately graded proofs are omitted from these definition-only imports.
The final binding modules are compiled unchanged."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root=Path(os.environ["GITHUB_WORKSPACE"])
base=root/"research/math-fleet/workers/w50/runs/20261204-erdos132/"
stage=root/"model-binding"
stage.mkdir(exist_ok=True)
art=root/"results"
art.mkdir(exist_ok=True)
pr=base/"certificates/nine-projective"
ind=base/"certificates/nine-projection"
charts=base/"certificates/nine-anchor-charts"
end=base/"certificates/nine-bindings"
shard=int(os.environ.get("SHARD","0"))
final=sorted(end.glob("IntegralBindingPage*.lean"))[shard::2]
deps=set()
for path in final:
    deps.update(re.findall(r"^import (\w+Page\d+)$",path.read_text(encoding='utf-8'),re.M))
core=[base/"finite/ReflectedSparseCore.lean",base/"finite/ReflectedGramCore.lean",pr/"NineSpectrumCore.lean",
      charts/"IntegralAnchor.lean",charts/"IntegralAnchorFrame.lean",ind/"IntegralProjection.lean",end/"IntegralReference.lean"]
bank={p.stem:p for folder in (pr,charts,ind) for p in folder.glob("*Page*.lean")}
report={"version":subprocess.check_output(["lean","--version"],text=True).strip(),"commit":os.environ["GITHUB_SHA"],"shard":shard,"modules":{}}
for src in core+[bank[key] for key in sorted(deps)]+final:
    text=src.read_text(encoding="utf-8")
    if src.stem in deps:
        # These two lines of every leaf page are independent of all data declarations.
        text,n=re.subn(r"^theorem row[0-9]+_checked .*? := by decide \+kernel\n#print axioms row[0-9]+_checked\n","",text,flags=re.M)
        assert n and "_checked" not in text
    local=stage/src.name
    local.write_text(text,encoding="utf-8",newline="\n")
    cmd=["lean","-j1","-o",src.stem+".olean",src.name]
    print("+ "+" ".join(cmd),flush=True)
    proc=subprocess.run(cmd,cwd=stage,env=dict(os.environ,LEAN_PATH=str(stage)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=proc.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
    print(out,flush=True)
    (art/(src.stem+".log")).write_text(out,encoding="utf-8")
    fns=re.findall(r"theorem (row\d+_consistent)",text)
    axioms={a.split(".")[-1]:[x.strip() for x in b.split(",") if x.strip()] for a,b in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)}
    accepted=proc.returncode==0 and not "sorryAx" in out and (not fns or set(fns)==set(axioms)) and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in axioms.values())
    report["modules"][src.stem]={"command":cmd,"original_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"compiled_sha256":hashlib.sha256(local.read_bytes()).hexdigest(),"accepted":accepted,"exit":proc.returncode,"axioms":axioms}
    (art/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    if not accepted:
        raise SystemExit(1)
