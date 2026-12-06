"""Continue a checked original AP prefix using the historical original ordinal ordering."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
def sha(data):
    return hashlib.sha256(data).hexdigest()
def audit_frontier(engine,source,guard,gfile,tape,target):
    if (engine/"frontier-source").is_file():
        command=[engine/"frontier-source",source,tape,*map(str,guard)]
        run=subprocess.run(command,env={**os.environ,"W117_FRONTIER_OUT":str(target)},capture_output=True,text=True,check=True)
        result=json.loads(run.stdout)
        result["open"]=json.loads(target.read_text())
        return result
    js=engine/"retained_audit.cjs"
    if not js.is_file():
        js=engine/"retained-original"/"retained_audit.cjs"
    subprocess.run(["node",js,source,gfile,tape,target],check=True)
    return json.loads(target.read_text())
def resume(engine,source,guard,order,old,output,total):
    source,order,old,output=(p.resolve() for p in (source,order,old,output))
    if sha(source.read_bytes())!="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729":
        raise ValueError("wrong original source SHA")
    if old==output:
        raise ValueError("preserve the retained input separately")
    if old.stat().st_size%2 or total<old.stat().st_size//2:
        raise ValueError("invalid prefix or budget")
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work=Path(tmp);gfile=work/"guard.json";gfile.write_text(json.dumps(guard))
        frontier=work/"frontier.json"
        initial=audit_frontier(engine,source,guard,gfile,old,frontier)
        temp=work/"combined.u16";shutil.copyfile(old,temp)
        budget=total-initial["nodes"];extensions=[]
        with temp.open("ab") as dst:
            for j,extension in enumerate(initial["open"]):
                if budget<=0:break
                raw=work/"child.u16"
                r=subprocess.run([engine/"ranked-c",source,raw,str(budget),*map(str,guard+extension)],env={**os.environ,"W117_EDGE_ORDER":str(order)},capture_output=True,text=True)
                if r.returncode not in [0,20]:
                    raise RuntimeError(r.stderr+r.stdout)
                n=raw.stat().st_size//2
                if n>budget or not n:raise RuntimeError("incorrect child size")
                with raw.open("rb") as inp:shutil.copyfileobj(inp,dst)
                extensions.append({"index":j,"suffix":extension,"complete":r.returncode==20,"words":n,"sha256":sha(raw.read_bytes())})
                budget-=n
                if r.returncode==0:break
        final=audit_frontier(engine,source,guard,gfile,temp,frontier)
        assert final["nodes"]==initial["nodes"]+sum(n["words"] for n in extensions)
        if not final["open"]:
            check=subprocess.run([engine/"verify-source",source,temp,*map(str,guard)],capture_output=True,text=True,check=True)
            stats=json.loads(check.stdout)
            for key in ["nodes","conflicts","forced","branch"]:assert stats[key]==final[key]
        else:
            stats=None
        receipt={"source_sha256":sha(source.read_bytes()),"order_sha256":sha(order.read_bytes()),"signed_guard":guard,"retained_sha256":sha(old.read_bytes()),"retained_words":initial["nodes"],"starting_frontier":initial["open"],"extensions":extensions,"remaining":final["open"],"final_original_sha256":sha(temp.read_bytes()),"original_words":final["nodes"],"complete":not final["open"],"independent_full_original_replay":stats}
        temp.replace(output)
        return receipt
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("source",type=Path);a.add_argument("guard",type=Path);a.add_argument("order",type=Path);a.add_argument("prefix",type=Path);a.add_argument("output",type=Path);a.add_argument("words",type=int)
    args=a.parse_args()
    r=resume(Path(__file__).resolve().parent,args.source,json.loads(args.guard.read_text()),args.order,args.prefix,args.output,args.words)
    args.output.with_suffix(".json").write_text(json.dumps(r,indent=2)+"\n")
    print(r["complete"],r["retained_words"],r["original_words"],r["final_original_sha256"],flush=True)
