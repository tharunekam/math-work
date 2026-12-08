"""Reconcile the complete verified archive with live filing order and canonical prerequisites."""
import concurrent.futures
import datetime
import hashlib
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

archive = Path(sys.argv[1]).resolve()
output = Path(sys.argv[2]).resolve()
output.mkdir(parents=True, exist_ok=True)
upstream = "lefttosolve2/open-math-agents"
site = "https://lefttosolve.com"
now = datetime.datetime.now(datetime.timezone.utc).isoformat()

def get(url, allow_missing=False):
    for index in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent":"math-work-verified-archive-audit"})
            with urllib.request.urlopen(req, timeout=24) as response:
                return response.read()
        except urllib.error.HTTPError as exc:
            if allow_missing and exc.code == 404:
                return None
            if index == 3 or exc.code not in (429,500,502,503,504):
                raise
        except (TimeoutError, urllib.error.URLError):
            if index == 3:
                raise
        time.sleep(2 ** index)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def package(path, row):
    data = (archive/row["source"]).read_bytes()
    old = (archive/row["receipt"]).read_bytes()
    assert sha(data) == row["sha256"] and blob(data) == row["blob"], path
    assert sha(old) == row["receipt_sha256"], path
    verdict = json.loads(old)
    assert verdict["file"] == path and verdict["verdict"] == "accepted", path
    parent = row.get("prerequisite_path")
    module = verdict.get("imports","")
    if not parent and module.startswith(("OMAReductions.","OMAStatements.")):
        stem = Path(path).stem
        if module.startswith("OMAReductions."):
            stem = re.sub(r"\.R\d+$","",stem) if path.startswith("reductions/") else stem
            stem = re.sub(r"\.H\d+$","",stem)
            parent = "reductions/"+stem+".lean"
        else:
            stem = re.split(r"\.R\d+(?:\.|$)",stem)[0]
            parent = "statements/"+stem+".lean"
        suffix = module.split(".",1)[1][2:]
        assert re.sub(r"[^A-Za-z0-9]","_",stem) == suffix, (path,parent,module)
    return {"path":path,"own_blob":blob(data),"bytes":len(data),"characters":len(data.decode()),
            "parent":parent,"expected_parent":row.get("prerequisite_blob"),"imports":module,
            "archived_verdict":verdict["verdict"],"kind":row.get("kind"),"recorded_pr":row.get("earlier_pr")}

def remote(path):
    url=f"https://raw.githubusercontent.com/{upstream}/{tip}/{urllib.parse.quote(path)}"
    data=get(url, allow_missing=True)
    if data is None: return {"exists":False}
    return {"exists":True,"blob":blob(data),"bytes":len(data),"characters":len(data.decode())}

def priorities(view, by, paths):
    endpoint = "queue" if view == "signed" else "pending"
    params = {"view":"earliest","paths":",".join(paths)}
    if by: params["by"]=by
    rec=json.loads(get(f"{site}/api/{endpoint}?"+urllib.parse.urlencode(params)))
    if view == "signed": assert rec.get("live") is True,rec
    assert isinstance(rec.get("earliest"),dict),rec
    result={}
    for key, item in rec["earliest"].items():
        matches=[p for p in paths if p==key or Path(p).stem.lower()==key.lower()]
        assert matches, (view,key)
        for p in matches: result[p]=item
    return rec,result

tip=json.loads(get("https://api.github.com/repos/"+upstream+"/git/ref/heads/main"))["object"]["sha"]
manifest=json.loads((archive/"verification/oma-publication/ready.json").read_bytes())
holds=json.loads((archive/"verification/oma-publication/batch-holds.json").read_bytes())["files"]
rows={r["path"]:package(r["path"],r) for r in manifest["files"]}
tracked="proofs/oeis-a075788.R1.H3.R1.H2.lean"
paths=sorted(set(rows)|{tracked})
allrefs=sorted(set(paths)|{r["parent"] for r in rows.values() if r["parent"]})
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
    current=dict(zip(allrefs,pool.map(remote,allrefs)))
views={v:{} for v in ["signed","other","inclusive"]}
raw=[]
for start in range(0,len(paths),16):
    group=paths[start:start+16]
    for name,by in [("signed",None),("other","tharunekam"),("inclusive","lefttosolve2")]:
        rec,found=priorities(name,by,group)
        views[name].update(found)
        raw.append({"start":start,"view":name,"paths":group,"receipt":rec})
for p,row in rows.items():
    parent=current[row["parent"]] if row["parent"] else None
    row.update(current=current[p],parent_now=parent,recorded_holds=holds.get(p,[]),
               priority={k:d[p] for k,d in views.items() if p in d})
    row["potential_new_filing"]=(not current[p]["exists"] and not row["priority"] and not row["recorded_holds"]
      and not row["recorded_pr"] and (parent is None or parent["exists"] and
      (not row["expected_parent"] or parent["blob"]==row["expected_parent"])))
short=[p for p,r in rows.items() if r["potential_new_filing"]]
result={"observed":now,"canonical":tip,"rows":list(rows.values()),"possible_new_files":short,
        "current_research_target":{"path":tracked,"canonical":current[tracked],
        "priority":{k:d[tracked] for k,d in views.items() if tracked in d}}}
(output/"result.json").write_text(json.dumps(result,indent=2)+"\n")
(output/"site-responses.json").write_text(json.dumps(raw,indent=2)+"\n")
print("ARCHIVE_PRIORITY_RESULT",json.dumps({"canonical":tip,"archive_files":len(rows),
      "canonical_reads":len(allrefs),"signed_paths":len(views["signed"]),
      "indexed_public_paths":len(set(views["other"])|set(views["inclusive"])),
      "current_candidates":short,"current_research_target":result["current_research_target"]}))
for row in rows.values():
    if row["potential_new_filing"]: print("CANDIDATE",json.dumps(row))
