"""Read-only exact W245 publication census. Run on the pinned W68 inventory checkout with GH_TOKEN limited to public reads. No submission or remote Git write occurs."""
from __future__ import annotations
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import time
import urllib.parse
import zipfile
from pathlib import Path

ROOT = Path.cwd()
OUT = ROOT / "w245-clearance"
OUT.mkdir(exist_ok=True)
SOURCE = ROOT / "w68" / "research/math-fleet/workers/w68/open-batch-index/audit.py"
spec = importlib.util.spec_from_file_location("w68_census", SOURCE)
w68 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w68)
UP = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
PKG = "tharunekam/math-work"
STAKED = "6c26315ddd4f7e13e9a937d7b649095133583290"
TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2"
PARTS = TARGET.split(".")
ROUTES = {"direct": ["proofs/"+TARGET+".lean"], "split": ["reductions/"+TARGET+".R1.lean"]+
          ["proofs/"+TARGET+".R1.H"+str(i)+".lean" for i in range(1,5)]}
OLDER = ["proofs/"+".".join(PARTS[:i])+".lean" for i in range(2,len(PARTS)) if i==2 or PARTS[i-1].startswith("H")]
WATCH = sorted(set(ROUTES["direct"]+ROUTES["split"]+OLDER))
PRE = ["reductions/"+".".join(PARTS[:i])+".lean" for i in range(2,len(PARTS)+1) if re.fullmatch(r"R\d+", PARTS[i-1])]
CHECKER = ["tools/check.sh","tools/lint.py","tools/oma_stage.lean","tools/oma_audit.lean","tools/step-disproofs-enabled","data/catalog.json","statements/Erdos107.erdos_107.lean"]
DATE = lambda: dt.datetime.now(dt.timezone.utc).isoformat()
def save(name, value):
    (OUT/name).write_text(json.dumps(value, indent=2, sort_keys=True)+"\n")
def cli(*args, timeout=150, data=None, cwd=None):
    proc=subprocess.run(args,capture_output=True,input=data,timeout=timeout,cwd=cwd)
    if proc.returncode:raise RuntimeError(f"{args[0]} {args[1]} exited {proc.returncode}: {proc.stderr.decode(errors='replace')[-380:]}")
    return proc.stdout
def api(url):return json.loads(cli("gh","api",url))
def public(endpoint,args):
    return json.loads(cli("curl","--fail","--silent","--show-error","--retry","2","--max-time","25",
                          "https://lefttosolve.com/api/"+endpoint+"?"+urllib.parse.urlencode(args)))
def tree_rows(repo, tree, paths):
    out={}
    raw=cli("git","-C",str(repo),"ls-tree","-z",tree,"--",*paths)
    for line in raw.rstrip(b"\0").split(b"\0") if raw else []:
        meta,path=line.split(b"\t",1);out[path.decode()]=meta.decode().split()[2]
    return out
def fetch(repo, remote, hashes):
    values=sorted(set(hashes))
    for i in range(0,len(values),48):
        cli("git","-C",str(repo),"-c","protocol.version=2","fetch","-q","--no-write-fetch-head","--no-tags","--filter=tree:0","--stdin",remote,
            data=("\n".join(values[i:i+48])+"\n").encode(),timeout=240)
def git_changes(repo, rows):
    """Exactly the merge-base names, including additions/deletions on either side of renames."""
    return w68.full_history_stage(rows,cache,budget,repo)
def refs(remote, pattern):
    raw=cli("git","ls-remote","https://github.com/"+remote+".git",pattern,timeout=100)
    return {ref:oid for oid,ref in (l.split() for l in raw.decode().splitlines())}
def fill_objects(repo, remote, commits, paths):
    """Consult each actual Git tree for the candidate files, fetching roots and touched directories in groups."""
    fetch(repo,remote,commits)
    commits=sorted(set(commits))
    stream=cli("git","-C",str(repo),"cat-file","--batch",data=("\n".join(commits)+"\n").encode())
    offset=0;roots={}
    for expected in commits:
        stop=stream.index(b"\n",offset);oid,kind,size=stream[offset:stop].decode().split()
        if oid!=expected or kind!="commit":raise ValueError("invalid commit batch")
        end=stop+1+int(size);text=stream[stop+1:end];root=text.split(b"\n",1)[0].decode().split()
        if root[0]!="tree" or not re.fullmatch(r"[0-9a-f]{40}",root[1]):raise ValueError("invalid root")
        roots[expected]=root[1];offset=end+1
    folders=sorted({p.split("/",1)[0] for p in paths})
    fetch(repo,remote,roots.values())
    rootdirs={root:tree_rows(repo,root,folders) for root in sorted(set(roots.values()))}
    fetch(repo,remote,[sha for ds in rootdirs.values() for sha in ds.values()])
    found={}
    for tree,ds in rootdirs.items():
        hit={}
        for folder,sub in ds.items():
            names=[p.partition("/")[2] for p in paths if p.partition("/")[0]==folder]
            hit.update({folder+"/"+n:v for n,v in tree_rows(repo,sub,names).items()})
        found[tree]=hit
    return {commit:found[root] for commit,root in roots.items()}
def add_title_prs(rows):
    """The site indexes individual submissions. Also inspect all three spellings in current PR titles, even on nonbatch PRs."""
    for query in ("Erdos107", '"Erdős 107"', '"Erdos 107"'):
        q=f"repo:{UP} is:pr is:open base:main in:title {query}"
        res=api("search/issues?"+urllib.parse.urlencode({"q":q,"per_page":100}))
        if res["incomplete_results"] or res["total_count"]!=len(res["items"]):raise RuntimeError("title search is incomplete")
        for issue in res["items"]:
            n=issue["number"]
            if n in rows:continue
            pr=api(f"repos/{UP}/pulls/{n}")
            if pr["state"]!="open" or pr["base"]["ref"]!="main":continue
            rows[n]={"number":n,"baseRefOid":pr["base"]["sha"],"headRefOid":pr["head"]["sha"],
                     "title":pr["title"],"createdAt":pr["created_at"],"updatedAt":pr["updated_at"],
                     "author":{"login":pr["user"]["login"]}}
def compare_all(rows):
    required={n:p for n,p in rows.items() if cache.get(p) is None}
    errs=git_changes(repo,required)
    ver=[];gaps=[];hits=[]
    for n,p in sorted(rows.items()):
        row=cache.get(p)
        item={"pr":n,"base":p["baseRefOid"],"head":p["headRefOid"]}
        if row is None:gaps.append({**item,"error":errs.get(n,"unverified changed-file list")});continue
        paths=json.loads(row[1]);hits.extend({**item,"path":f} for f in paths if f in WATCH)
        ver.append({**item,"changed":row[0],"paths":paths})
    with gzip.open(OUT/"current-changed-paths.jsonl.gz","wt") as f:
        for v in ver:print(json.dumps(v,separators=(",",":")),file=f)
    save("all-author-hits.json",hits);save("unresolved.json",gaps)
    return len(required),len(ver),hits,gaps

report={"started":DATE(),"target":TARGET,"routes":ROUTES,"ancestor_direct_proofs":OLDER,
        "scope":"All open base-main [batch] PRs, matched nonbatch Erdos107 titles, official individual pending and signed indexes, and all submission fork branches."}
save("clearance.json",report)
try:
    z=ROOT/"previous-w68.zip"
    if hashlib.sha256(z.read_bytes()).hexdigest()!="f706a93d1df72e7cff249804bcd087b4fd7f5a34802043d031424ea48169dfa0":
        raise ValueError("historic full inventory ZIP digest mismatch")
    with zipfile.ZipFile(z) as archive:
        meta=json.loads(archive.read("summary.json"))
        data=archive.read("verified-versions.jsonl.gz")
        if hashlib.sha256(data).hexdigest()!=meta["checksums"]["verified-versions.jsonl.gz"]:raise ValueError("historic changed file digest mismatch")
        cache=w68.Cache(OUT/"cache.sqlite")
        archived=0
        for line in gzip.decompress(data).splitlines():
            v=json.loads(line);cache.put({"number":v["pr"],"baseRefOid":v["base"],"headRefOid":v["head"],"changedFiles":v["changed_files"]},
                                       v["paths"],method="W68-checked-immutable-cache");archived+=1
    report["pinned_archive"]={"run":meta["run"],"terminal_count":meta["listed"],"checked":meta["verified"],"gaps":meta["unresolved"],"all_immutable_versions":archived}
    budget=w68.Budget(70);repo=ROOT/"native-pr.git"
    cli("git","init","--bare","-q",str(repo))
    for n,proj in (("origin",UP),("fork",FORK)):
        cli("git","-C",str(repo),"remote","add",n,"https://github.com/"+proj+".git")
        cli("git","-C",str(repo),"config","remote."+n+".promisor","true")
        cli("git","-C",str(repo),"config","remote."+n+".partialclonefilter","tree:0")
    listed,info=w68.inventory(budget);report["inventory"]=info
    if not info["complete"]:raise RuntimeError("all-author open batch roster was incompletely listed")
    report["open_batch_count"]=len(listed)
    add_title_prs(listed)
    old=len(listed);count,ok,hits,gaps=compare_all(listed)
    report["first_pass"]={"count":old,"previously_unchecked":count,"checked":ok,"gaps":len(gaps),"hits":hits}
    save("clearance.json",report)
    since=(dt.datetime.fromtimestamp(info["cutoff_epoch"],dt.timezone.utc)-dt.timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
    delta=w68.oma.open_competing_batches(updated_since=since)
    listed.update(delta);add_title_prs(listed)
    count,ok,hits,gaps=compare_all(listed)
    report["terminal_profiles"]={"all_listed":len(listed),"changed_since":since,"delta":len(delta),"previously_unchecked":count,"checked":ok,
            "gaps":len(gaps),"hits":hits,"check_end":DATE(),"note":"Retains a conservatively larger initial set if PRs closed during the census."}
    head=refs(UP,"refs/heads/main")["refs/heads/main"]
    main=fill_objects(repo,"origin",[STAKED,head],WATCH+PRE+CHECKER)
    present={p:main[head][p] for p in WATCH if p in main[head]}
    changes={p:[main[STAKED].get(p),main[head].get(p)] for p in PRE+CHECKER if main[STAKED].get(p)!=main[head].get(p)}
    report["canonical"]={"base":STAKED,"head":head,"present":present,"prerequisite_blobs":{p:main[head].get(p) for p in PRE},"changed_tools_or_prerequisites":changes}
    if main[STAKED].get(PRE[-1])!="fed3527ea7c3182327813dc1d80cbc78b6fcfbeb" or any(p not in main[head] for p in PRE):raise RuntimeError("registered prerequisite unavailable")
    branches=refs(FORK,"refs/heads/*")
    fork_tip_data=fill_objects(repo,"fork",branches.values(),WATCH)
    related={ref:{"head":oid,"paths":fork_tip_data[oid]} for ref,oid in branches.items() if fork_tip_data[oid]}
    report["fork"]={"checked":len(branches),"matched_branches":related}
    seq=public("queue",{"view":"earliest","paths":",".join(WATCH)})
    if seq.get("live") is not True or seq.get("enabled") is not True or not isinstance(seq.get("earliest"),dict):raise RuntimeError("signed queue unavailable")
    prior=public("pending",{"view":"earliest","by":"tharunekam","paths":",".join(WATCH)})
    if not isinstance(prior.get("earliest"),dict):raise RuntimeError("pending index unavailable")
    report["signed"]=seq;report["pending"]=prior
    report["status"]="CLEAR_AT_OBSERVATION" if not (gaps or hits or changes or present or related or seq["earliest"] or prior["earliest"]) else "REVIEW_REQUIRED"
except Exception as exc:
    report["status"]="WAITING";report["error"]=str(exc)[:650]
    raise
finally:
    report["finished"]=DATE();save("clearance.json",report);print(json.dumps(report,indent=2),flush=True)
