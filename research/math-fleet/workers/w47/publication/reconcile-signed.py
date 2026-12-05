"""Reconcile the signed-publisher intake with public queue paths and exact canonical proof blobs."""
import argparse
import datetime
import json
from pathlib import Path
import subprocess
import urllib.parse
import urllib.request

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("intake",type=Path)
    p.add_argument("repo",type=Path)
    p.add_argument("commit")
    p.add_argument("intake_blob")
    p.add_argument("out",type=Path)
    args=p.parse_args()
    files=json.loads(args.intake.read_text())
    if isinstance(files,dict):
        files=files["files"]
    rows=[{k:r.get(k) for k in ("path","kind","blob","source_branch")} for r in files]
    assert len({r["path"] for r in rows})==len(rows)
    paths=[r["path"] for r in rows]
    tree=subprocess.check_output(["git","-C",str(args.repo),"ls-tree",args.commit,"--",*paths],text=True)
    canonical={line.split("\t")[1]:line.split()[2] for line in tree.splitlines()}
    earliest={}
    for i in range(0,len(rows),12):
        group=paths[i:i+12]
        params=urllib.parse.urlencode({"view":"earliest","paths":",".join(group)})
        request=urllib.request.Request("https://www.lefttosolve.com/api/queue?"+params,headers={"User-Agent":"Mozilla/5.0","Accept":"application/json"})
        with urllib.request.urlopen(request,timeout=20) as response:
            batch=json.load(response)
        assert batch["live"] and batch["enabled"]
        entries=batch["earliest"]
        assert all(k in group for k in entries)
        earliest.update(entries)
    for r in rows:
        r["canonical_blob"]=canonical.get(r["path"])
        r["exact_on_main"]=r["canonical_blob"]==r["blob"]
        r["earliest_queue_entry"]=earliest.get(r["path"])
    result={"observed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"canonical_commit":args.commit,"intake_blob":args.intake_blob,"method":"Exact path and Git blob comparison on the named revision. The queue returns the earliest record by any handle for each path. Queue presence is distinct from a GitHub pull request or a canonical merge.","rows":rows}
    args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(len(rows),"intake",sum(r["exact_on_main"] for r in rows),"exact canonical",len(earliest),"queue paths",sum(v["handle"]=="tharunekam" for v in earliest.values() if v),"ours")
    for r in rows:
        if r.get("source_branch","") and r["source_branch"].split("/")[-1] in ("w95","w99","w103","w115"):
            print(r["source_branch"],r["exact_on_main"],r["earliest_queue_entry"])
if __name__=="__main__":main()
