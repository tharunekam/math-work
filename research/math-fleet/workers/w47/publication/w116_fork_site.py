"""Independent W116 historical baseline, current signed receipts and full fork-tree census."""
import ast
import datetime as dt
import gzip
import hashlib
import json
import re
import subprocess
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

ROOT=Path.cwd()
OUT=ROOT/"result"
OUT.mkdir(exist_ok=True)
W=ROOT/"release/research/math-fleet/workers/w116/delivery/READY_FOR_PUBLISH.json"
PACKET=json.loads(W.read_text(encoding="utf-8"))
WATCH=set(PACKET["exclusion_paths"])
FORK="tharunekam/open-math-agents"
TARGET="refs/heads/"+PACKET["fork_branch"]
assert len(WATCH)==13 and PACKET["fork_head"]=="37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8"

def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def save(name,val):
    (OUT/name).write_text(json.dumps(val,indent=2,sort_keys=True)+"\n",encoding="utf-8")

def site():
    result={}
    for route,extra in [("queue",{}),("pending",{"by":"tharunekam"})]:
        args={"view":"earliest","paths":",".join(sorted(WATCH)),**extra}
        url="https://lefttosolve.com/api/"+route+"?"+urllib.parse.urlencode(args)
        req=urllib.request.Request(url,headers={"User-Agent":"W116-release-readback"})
        with urllib.request.urlopen(req,timeout=30) as resp:
            assert resp.status==200
            data=json.load(resp)
        assert isinstance(data.get("earliest"),dict)
        if route=="queue": assert data.get("live") is True and data.get("enabled") is True
        result[route]=data
    return {"observed":stamp(),"clear":all(not v["earliest"] for v in result.values()),"routes":result}

def historical():
    archive=ROOT/"w245.zip"
    digest=hashlib.sha256(archive.read_bytes()).hexdigest()
    assert digest=="f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28"
    with zipfile.ZipFile(archive) as z:
        def member(base):
            a=[n for n in z.namelist() if Path(n).name==base]
            assert len(a)==1,(base,a)
            return z.read(a[0])
        report=json.loads(member("clearance.json"))
        rows=[json.loads(line) for line in gzip.decompress(member("current-changed-paths.jsonl.gz")).splitlines()]
    terminal=report["terminal_profiles"]
    assert len(rows)==len({v["pr"] for v in rows})==terminal["all_listed"]==terminal["checked"]==6464
    assert terminal["gaps"]==0
    hits=[{"pr":v["pr"],"head":v["head"],"base":v["base"],"hits":sorted(WATCH.intersection(v["paths"]))}
          for v in rows if WATCH.intersection(v["paths"])]
    return {"source_run":47542558178,"artifact":15947588488,"sha256":digest,"as_of":terminal["check_end"],
            "recorded_versions":len(rows),"recorded_empty_diffs":sum(v["changed"]==0 for v in rows),
            "hits":hits,"scope":"Historical W245 all-author snapshot, independently replayed for the 13 W116 paths."}

def fork_trees():
    # Reuse the exact read-only native implementation used successfully for 208 fork
    # branches by W245 without importing its unrelated POSIX write-lock publisher.
    source=ROOT/"baseline/research/math-fleet/workers/w245/publication/check_census.py"
    names={"cli","fetch","refs","tree_rows","fill_objects"}
    keep=[n for n in ast.parse(source.read_text(encoding="utf-8")).body
          if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in keep}==names
    ns={"subprocess":subprocess,"re":re}
    exec(compile(ast.Module(body=keep,type_ignores=[]),str(source),"exec"),ns)
    refs,fill,cli=ns["refs"],ns["fill_objects"],ns["cli"]
    repo=OUT/"fork.git"
    cli("git","init","--bare",str(repo))
    cli("git","-C",str(repo),"remote","add","fork","https://github.com/"+FORK+".git")
    current=refs(FORK,"refs/heads/*")
    trees={}
    for attempt in range(3):
        needed=set(current.values())-trees.keys()
        if needed: trees.update(fill(repo,"fork",needed,sorted(WATCH)))
        fresh=refs(FORK,"refs/heads/*")
        if current==fresh:break
        current=fresh
    else:raise ValueError("fork tip set kept changing across all three snapshots")
    assert current[TARGET]==PACKET["fork_head"]
    matches={ref:{"head":head,"paths":trees[head]} for ref,head in current.items() if trees[head]}
    assert matches[TARGET]["paths"]=={p:v["blob"] for p,v in PACKET["files"].items()}
    return {"observed":stamp(),"branches":len(current),"distinct_heads":len(set(current.values())),
            "all_heads":current,"matches":matches,"ready_branch":TARGET,"head":current[TARGET]}

initial=site()
save("site-initial.json",initial)
print("SITE_INITIAL",json.dumps(initial),flush=True)
base=historical()
save("w245-w116-baseline.json",base)
print("HISTORICAL",json.dumps(base),flush=True)
fork=fork_trees()
save("fork-trees.json",fork)
print("FORK",json.dumps({k:v for k,v in fork.items() if k!="all_heads"}),flush=True)
terminal=site()
save("site-terminal.json",terminal)
print("SITE_TERMINAL",json.dumps(terminal),flush=True)
