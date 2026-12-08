"""Inspect recent upstream/fork PRs, earlier topic PRs and all officially numbered alternatives."""
import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import time
import urllib.parse
import urllib.request

target = "oeis-a075788.R1.H3.R1.H2"
origin = "lefttosolve2/open-math-agents"
fork = "tharunekam/open-math-agents"
out = Path("receipts")
out.mkdir(exist_ok=True)
def read(url):
    headers = {"Accept":"application/json","User-Agent":"math-work-duplicate-check"}
    if url.startswith("https://api.github.com/"):
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=40) as resp:
        assert resp.status == 200
        return json.load(resp)
def github(path, params):
    return read("https://api.github.com/"+path+"?"+urllib.parse.urlencode(params))
paths = ["proofs/"+target+".lean"] + [f"reductions/{target}.R{i}.lean" for i in range(1,100)]
observations = []
for i in range(0,len(paths),18):
    for mode,url,by in (("signed","queue",None),("other","pending","tharunekam"),("inclusive","pending","lefttosolve2")):
        params = {"view":"earliest","paths":",".join(paths[i:i+18])}
        if by: params["by"]=by
        res = read("https://lefttosolve.com/api/"+url+"?"+urllib.parse.urlencode(params))
        assert isinstance(res.get("earliest"),dict) and set(res["earliest"]) <= set(paths[i:i+18])
        if mode=="signed": assert res.get("live") is True
        else: assert res.get("asOf")
        observations.append({"offset":i,"view":mode,"response":res})
(out/"complete-numbered-priorities.json").write_text(json.dumps(observations,indent=2)+"\n")
print("OFFICIAL_NUMBERED_PRIORITY",json.dumps(observations),flush=True)
cutoff = "2026-12-08T01:20:00Z"
# Every recent PR, including opaque batches, and all earlier PRs whose public metadata names the topic.
candidates = {}
def add(repo,p):
    candidates[repo,p["number"]]={"repository":repo,"n":p["number"],"state":p["state"],"head":p["head"]["sha"],"title":p["title"],"updated":p["updated_at"]}
for repo in (origin,fork):
    page=1
    while True:
        items=github(f"repos/{repo}/pulls",{"state":"all" if repo==origin else "open","sort":"updated","direction":"desc","per_page":100,"page":page})
        for p in items:
            if repo==fork or p["updated_at"]>=cutoff: add(repo,p)
        if len(items)<100 or (repo==origin and items[-1]["updated_at"]<cutoff): break
        page+=1
for term in ('"oeis-a075788"','"Mordell" "82"'):
    page=1
    while True:
        result=github("search/issues",{"q":f"repo:{origin} is:pr {term}","per_page":100,"page":page})
        assert not result.get("incomplete_results") and result["total_count"]<=1000
        for row in result["items"]:
            key=(origin,row["number"])
            if key not in candidates:
                p=github(f"repos/{origin}/pulls/{row['number']}",{})
                add(origin,p)
        if len(result["items"])<100: break
        page+=1
repo=out.parent/"upstream-pr-heads.git"
subprocess.run(["git","init","--bare","-q",str(repo)],check=True)
def git(*args,data=None):
    return subprocess.check_output(["git","-C",str(repo),*args],input=data)
for remote_name,full in (("canonical",origin),("fork",fork)):
    git("remote","add",remote_name,"https://github.com/"+full+".git")
    heads=sorted({r["head"] for r in candidates.values() if r["repository"]==full})
    for i in range(0,len(heads),45):
        git("fetch","-q","--depth=1","--no-tags","--filter=blob:none","--no-write-fetch-head","--stdin",remote_name,data=("\n".join(heads[i:i+45])+"\n").encode())
matches={}
for h in {r["head"] for r in candidates.values()}:
    actual=git("ls-tree",h,"--",*paths).decode().splitlines()
    if actual: matches[h]=[line.split("\t") for line in actual]
data={"cutoff":cutoff,"end":datetime.datetime.now(datetime.timezone.utc).isoformat(),
      "pr_heads":list(candidates.values()),"hits":[{**r,"files":matches[r["head"]]} for r in candidates.values() if r["head"] in matches]}
(out/"exact-upstream-pr-coverage.json").write_text(json.dumps(data,indent=2)+"\n")
print("READBACK_PR_HEADS",len(candidates),"DISTINCT",len({p["head"] for p in candidates.values()}),"EXACT_HITS",json.dumps(data["hits"]),flush=True)
