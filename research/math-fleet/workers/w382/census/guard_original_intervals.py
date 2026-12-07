"""Select only the four evidenced timeouts; skip newly owned, active, or recovered originals."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime

here=Path(__file__).resolve().parent
plan=json.loads((here/"fibre21-failed-lanes.json").read_bytes())
repo="tharunekam/math-work"
assert os.environ["GITHUB_REPOSITORY"] == repo

def get(path):
    return json.loads(subprocess.check_output(["gh","api","repos/"+repo+"/"+path],text=True,encoding="utf-8"))

def emit(k,x):
    with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as out:
        out.write(k+"="+(json.dumps(x,separators=(",",":")) if not isinstance(x,str) else x)+"\n")

def names_for(run_id):
    ans=get(f"actions/runs/{run_id}/artifacts?per_page=100")
    assert ans["total_count"] <= 100
    return {a["name"] for a in ans["artifacts"] if not a["expired"]}

def owner_names():
    ref=get("git/ref/heads/research/math-fleet/w382")["object"]["sha"]
    tree=get("git/commits/"+ref)["tree"]["sha"]
    for name in (".github","workflows"):
        t=get("git/trees/"+tree)
        assert not t["truncated"]
        entry,=[e for e in t["tree"] if e["type"]=="tree" and e["path"]==name]
        tree=entry["sha"]
    t=get("git/trees/"+tree)
    assert not t["truncated"]
    return ref,[row["path"] for row in t["tree"]]

if sys.argv[1]=="matrix":
    rid=plan["original_run"]
    run=get(f"actions/runs/{rid}")
    assert run["head_sha"]==plan["source"] and run["path"]==".github/workflows/w382-fibre21.yml"
    base=get(f"actions/artifacts/{plan['base_artifact']}")
    assert base["name"]=="fibre21-base" and base["digest"]==plan["base_digest"] and not base["expired"]
    assert base["workflow_run"]["id"]==rid and base["workflow_run"]["head_sha"]==plan["source"]
    art=names_for(rid)
    jobs=get(f"actions/runs/{rid}/jobs?per_page=100")
    assert len(jobs["jobs"])==jobs["total_count"]
    jobs={j["id"]:j for j in jobs["jobs"]}
    owner,wfs=owner_names()
    workers=[];joins=[];skips={}
    for e in plan["lanes"]:
        i=e["index"]; j=jobs[e["job"]]
        assert j["name"]==f"parts ({i}) / kernel"
        dedicated=[w for w in wfs if re.search(r"w382-(?:fibre21|population21).*?(?:lane|part)[-_]?0*"+str(i)+r"(?:[-_.]|$)",w,re.I)]
        parts={f"fibre21-part-{i}",f"fibre21-part-{i:02}"}
        if dedicated or art & parts or j["status"]!="completed" or j["conclusion"] not in ("cancelled","timed_out","failure"):
            skips[str(i)]=[j["status"],j["conclusion"],dedicated,sorted(art&parts)]
            continue
        dt=lambda v:datetime.fromisoformat(v.replace("Z","+00:00"))
        assert (dt(j["completed_at"])-dt(j["started_at"])).total_seconds() >= 350*60
        assert any("Compile the finite decision" in s["name"] and s["conclusion"] in ("cancelled","failure","timed_out") for s in j["steps"])
        assert not any("upload-artifact" in s["name"] and s["conclusion"]=="success" for s in j["steps"])
        joins.append(dict(lane=i))
        for w,gs in enumerate(e["workers"]):
            assert 1<=len(gs)<=5
            workers.append(dict(lane=i,worker=w,**{f"g{p}":str(gs[p]) if p<len(gs) else "-1" for p in range(5)}))
    evidence=dict(original=rid,owner=owner,selected=joins,skipped=skips)
    print(json.dumps(evidence),flush=True)
    emit("workers",{"include":workers})
    emit("joins",{"include":joins})
    emit("count",str(len(joins)))
elif sys.argv[1]=="pending":
    lane=int(sys.argv[2]);names=names_for(os.environ["GITHUB_RUN_ID"])
    for i,v in enumerate(sys.argv[3:]):
        g=int(v);emit(f"g{i}","1" if g>=0 and f"fibre21-L{lane}-I{g}" not in names else "0")
else:
    raise ValueError(sys.argv[1])
