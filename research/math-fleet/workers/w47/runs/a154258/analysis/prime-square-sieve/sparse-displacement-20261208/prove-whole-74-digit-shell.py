"""Generate PARI certificates in bounded shards and join all 55,279 eligible H2 inputs."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import os
import sys

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location("shell",HERE/"prove-whole-prime-square-shell.py")
shell=module_from_spec(spec)
spec.loader.exec_module(shell)
plan_dir=HERE/"complete-prime-square-B32-candidates"

def read_plan():
    manifest=json.loads((plan_dir/"manifest.json").read_text())
    assert manifest["root"]["B"]==32 and manifest["domain"]==55279 and manifest["distinct_candidates"]==1433
    groups=[]
    for filename in manifest["blocks"]:
        groups.extend(json.loads((plan_dir/filename).read_text()))
    assert len(groups)==1433
    return {**manifest,"groups":groups}

def build(plan,shard):
    if not 0<=shard<8: raise ValueError(shard)
    begin, end=200*shard,min(200*(shard+1),len(plan["groups"]))
    for pos in range(begin,end,50):
        rows=[]
        for idx in range(pos,min(pos+50,end)):
            group=plan["groups"][idx]
            cert=shell.curves.certify(int(group["p"]), shell.OUT/f"pari-74-{idx:04d}.txt")
            assert cert["prime"]==group["p"]
            rows.append({"index":idx,"D":group["D"],"cert":cert})
        dest=shell.OUT/f"shell-B32-block-{pos//50:02d}.json"
        dest.write_text(json.dumps(rows,separators=(",",":"))+"\n")
        print(dest.name,len(rows),flush=True)
        if os.environ.get("GH_TOKEN"):shell.persist(dest,"whole-shell-B32")

def main():
    plan=read_plan()
    shell.OUT.mkdir(exist_ok=True)
    if sys.argv[1]=="build":
        build(plan,int(sys.argv[2]))
        return
    if sys.argv[1]!="replay":raise ValueError(sys.argv[1])
    result=shell.replay(plan,Path(sys.argv[2]))
    out=shell.OUT/"whole-shell-B32-receipt.json"
    out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)
    if os.environ.get("GH_TOKEN"):shell.persist(out,"whole-shell-B32")
if __name__=="__main__":main()
