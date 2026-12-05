"""Check all worker release blobs and its prerequisite directly against one canonical Git tree."""
import json
from datetime import datetime,timezone
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"next-census"))
import w114_census as c

out=Path("verified");out.mkdir(exist_ok=True)
m=json.loads(Path(__file__).with_name("clean.json").read_bytes())
expected={p:v["blob"] for p,v in m["files"].items()}
expected[m["prerequisite"]]=m["prerequisite_blob"]
repo=Path("canonical.git");c.init_repo(repo,c.UPSTREAM)
head=c.list_refs(c.UPSTREAM,["main"])["refs/heads/main"]
c.fetch(repo,[head],commits=True)
commit=next(c.objects(repo,[head]))[1]
root=commit.splitlines()[0].split()[1].decode()
c.fetch(repo,[root])
entries=dict((n,h) for _,n,h in c.tree_entries(next(c.objects(repo,[root]))[1]) if n in {"proofs","reductions"})
if set(entries)!={"proofs","reductions"}:raise ValueError("canonical submission directories missing")
c.fetch(repo,entries.values())
actual={}
for sub,oid in entries.items():
    for _,name,hsh in c.tree_entries(next(c.objects(repo,[oid]))[1]):
        path=sub+"/"+name
        if path in expected:actual[path]=hsh
rows={p:{"expected":h,"on_main":actual.get(p),"matches":actual.get(p)==h} for p,h in expected.items()}
if not rows[m["prerequisite"]]["matches"]:raise ValueError("unexpected release prerequisite")
result={"checked":datetime.now(timezone.utc).isoformat(),"canonical":head,"tree":root,"directory_trees":entries,
        "release_head":m["head"],"files":rows}
(out/"canonical.json").write_text(json.dumps(result,indent=2)+"\n")
for p,v in rows.items():print("CANONICAL",p,v["on_main"],v["matches"],flush=True)
print("At upstream main",head,"matched release files",sum(rows[p]["matches"] for p in m["files"]),"/",len(m["files"]),flush=True)
