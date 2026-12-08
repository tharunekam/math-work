"""Read the exact canonical ancestor and child trees from an immutable normal Git checkout."""
import concurrent.futures
import datetime as dt
import os
import urllib.parse
import urllib.request
import json
from pathlib import Path
import subprocess
import sys

canonical, manifest, output = map(Path, sys.argv[1:])
targets = json.loads(manifest.read_bytes())
paths = set(targets["ancestors"])
paths.update(row["path"] for row in targets["descendants"])
paths.update((targets["w382"]["parent"], targets["a330"]))
def read_json(url, auth=False):
    headers={"User-Agent":"open-math-agents-existing-release-readback","Accept":"application/json"}
    if auth:
        headers["Authorization"]="Bearer "+os.environ["GITHUB_TOKEN"]
    req=urllib.request.Request(url,headers=headers)
    with urllib.request.urlopen(req,timeout=30) as response:
        return json.load(response)

repo="https://api.github.com/repos/lefttosolve2/open-math-agents"
def pr(number):
    try:
        info=read_json(repo+f"/pulls/{number}",True)
        files=read_json(repo+f"/pulls/{number}/files?per_page=100",True)
        if not isinstance(files,list) or info["changed_files"]!=len(files):
            raise ValueError("incomplete original PR file list")
        return {"number":number,"title":info["title"],"state":info["state"],"merged_at":info["merged_at"],
                "head":info["head"]["sha"],"base":info["base"]["sha"],"branch":info["head"]["ref"],
                "files":[{"path":f["filename"],"pr_blob":f["sha"]} for f in files]}
    except Exception as e:
        return {"number":number,"error":repr(e)}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as work:
    prs=list(work.map(pr,[193210,220573,220725,221058,221460,222000,222025,226118]))
for pull in prs:
    paths.update(f["path"] for f in pull.get("files",[]))
head = subprocess.check_output(["git", "-C", str(canonical), "rev-parse", "HEAD"], text=True).strip()
args = ["git", "-C", str(canonical), "ls-tree", "-z", head, "--", *sorted(paths)]
data = subprocess.check_output(args)
objects = {}
for row in data.split(b"\0"):
    if not row:
        continue
    meta, name = row.decode().split("\t", 1)
    mode, kind, oid = meta.split()
    if mode != "100644" or kind != "blob" or name not in paths:
        raise ValueError("unexpected canonical entry")
    objects[name] = oid
parents = {path: {**row, "actual_blob": objects.get(path),
                   "canonical": objects.get(path) == row["blob"]} for path, row in targets["ancestors"].items()}
descendants = [{**row, "canonical_blob": objects.get(row["path"]),
                "first_external_parent_on_main": parents[row["parent"]]["canonical"]} for row in targets["descendants"]]
report = {"head": head, "command": args, "traversed_paths": len(paths), "ancestors": parents,
          "descendants": descendants, "w382": {**targets["w382"], "actual_blob": objects.get(targets["w382"]["parent"])},
          "a330": {"path": targets["a330"], "actual_blob": objects.get(targets["a330"])}}
for pull in prs:
    for file in pull.get("files",[]):
        file["canonical_blob"]=objects.get(file["path"])
report["original_fleet_prs"]=prs
report["utc"]=dt.datetime.now(dt.timezone.utc).isoformat()
report["locally_eligible_first_parents"]=[p for p in parents if parents[p]["canonical"]]
site_candidates=sorted({row["path"] for row in descendants if row["first_external_parent_on_main"] and row["canonical_blob"]!=row["verified_blob"]})
report["fresh_site_views"]=[]
for offset in range(0,len(site_candidates),8):
    chunk=site_candidates[offset:offset+8]
    for endpoint,owner in (("queue",""),("pending","lefttosolve2"),("pending","tharunekam")):
        query={"paths":",".join(chunk),"view":"earliest"}
        if owner: query["by"]=owner
        url="https://lefttosolve.com/api/"+endpoint+"?"+urllib.parse.urlencode(query)
        try:
            view=read_json(url)
            if not isinstance(view.get("earliest"),dict) or not set(view["earliest"])<=set(chunk):
                raise ValueError("invalid priority body")
            if endpoint=="queue" and not (view.get("enabled") and view.get("live")):
                raise ValueError("signed queue unavailable")
            report["fresh_site_views"].append({"url":url,"response":view})
        except Exception as e:
            report["fresh_site_views"].append({"url":url,"error":repr(e)})
output.write_text(json.dumps(report, indent=2) + "\n")
print("CANONICAL_RELEASE_TREES " + json.dumps(report, separators=(",", ":")))
