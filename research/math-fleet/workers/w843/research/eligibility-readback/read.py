"""Verify the three completed original census ZIPs and read current registered eligibility."""
from datetime import datetime, timezone
from hashlib import sha256
from io import BytesIO
import gzip
import json
import os
from pathlib import Path
import subprocess
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import ZipFile

OUT = Path("result")
OUT.mkdir(exist_ok=True)
BASE = "Erdos687.erdos_687.parts.iii"
STEP = BASE+".R3.H1.R1.H1"
MASS = STEP+".R1.H1"
TARGETS = ["proofs/"+STEP+".lean", "reductions/"+STEP+".R2.lean",
           "proofs/"+MASS+".lean", "reductions/"+MASS+".R1.lean"]
RUN = 47662102278
HEAD = "f613d0f54fae6f7734e779aa2ae06ffd2b0c9a5b"
BUNDLES = {
    "workers": (16002918873,19328,"efc69fbd474285179f356b7b1a81d5115ea4fc5c92ba41b968115b678fcbd47b"),
    "fork": (16003941895,12146,"7ae49c76731ae971c7e23c6b3ab07756af118257f0838d3d5d6a230ee895d511"),
    "tharunekam": (16002959999,734,"5e967356838d39b18d6029a1130132eb42593734b3e8e3250c65f45b3708d083"),
}


def now():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds").replace("+00:00","Z")


def save(name, data):
    (OUT/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n", encoding="utf-8")


def original(kind):
    ident, size, expected = BUNDLES[kind]
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ident}"
    def get(url):
        return subprocess.check_output(["gh","api",url])
    meta = json.loads(get(endpoint))
    assert (meta["id"],meta["workflow_run"]["id"],meta["workflow_run"]["head_sha"]) == (ident,RUN,HEAD)
    assert meta["size_in_bytes"]==size and meta["digest"]=="sha256:"+expected
    raw=get(endpoint+"/zip")
    assert len(raw)==size and sha256(raw).hexdigest()==expected
    (OUT/(kind+".zip")).write_bytes(raw)
    with ZipFile(BytesIO(raw)) as bundle:
        assert bundle.testzip() is None
        return {n:json.loads(gzip.decompress(bundle.read(n))) for n in bundle.namelist() if n.endswith(".json.gz")}


def changed(snapshot):
    old, new=snapshot["heads"], snapshot["ending_refs"]
    return {k:[old.get(k),new.get(k)] for k in set(old)|set(new) if old.get(k)!=new.get(k)}


def replay():
    w=original("workers")["workers.json.gz"]
    f=original("fork")["fork.json.gz"]
    pr=original("tharunekam")["tharunekam-paths.json.gz"]
    assert w["worker_head_count"]==len(w["heads"])==270 and w["unique_manifest_blobs"]==1684
    assert f["fork_branches"]==len(f["heads"])==222 and f["distinct_submission_directories"]==317
    assert pr["complete"] and pr["provider_open"]==pr["inventoried_open"]
    matched={}
    for label,target in [("step",STEP),("mass",MASS),("parent",BASE),("analytic_parent",BASE+".R3.H1")]:
        records=[]
        for sha, entry in w["matching_manifests"].items():
            if target in entry["ids"]:
                records.append({"git_blob":sha,"scope":entry["scope"],"paths":sorted(entry["files"])})
        matched[label]=records
    delta={}
    for branch,entry in f["material_fork_files"].items():
        files={k:v for k,v in entry["files"].items() if k in TARGETS}
        if files: delta[branch]={"head":entry["head"],"paths":files}
    report={"observed":now(),"workers":w["worker_head_count"],"unique_manifests":w["unique_manifest_blobs"],
            "manifest_bytes":w["manifest_bytes_read"],"worker_ref_changes":changed(w),"manifest_hits":matched,
            "fork_heads":f["fork_branches"],"fork_directories":f["distinct_submission_directories"],
            "fork_ref_changes":changed(f),"fork_path_hits":delta,"fork_repo_pull_requests":pr}
    save("originals-reviewed.json",report)
    print("CENSUS_READBACK",json.dumps(report,separators=(",",":")),flush=True)


def visit(label,url):
    began=now()
    req=Request(url,headers={"Accept":"application/json","User-Agent":"open-math-agents exact public readback"})
    for attempt in range(3):
        try:
            with urlopen(req,timeout=35) as resp:
                code,headers,body=resp.status,dict(resp.headers),resp.read()
            break
        except HTTPError as error:
            code,headers,body=error.code,dict(error.headers),error.read()
            if code<500 or attempt==2: break
        except URLError as error:
            code,headers,body=0,{},str(error).encode()
            if attempt==2: break
        time.sleep(2*(attempt+1))
    meta={"start":began,"end":now(),"request":url,"status":code,"headers":headers,
          "sha256":sha256(body).hexdigest(),"bytes":len(body)}
    (OUT/(label+".body")).write_bytes(body)
    save(label+".http.json",meta)
    try: value=json.loads(body)
    except ValueError: value=None
    return code,value,meta


def production():
    api="https://www.lefttosolve.com/api/"
    report={}
    all_ok=True
    for name in (STEP,MASS):
        code,obj,meta=visit("registered-"+name,api+"problems/"+name)
        valid=code==200 and isinstance(obj,dict) and obj.get("proofFile")=="proofs/"+name+".lean" and obj.get("kind")=="step"
        all_ok &= valid
        report[name]={"valid":valid,"observed":meta["end"],"http":code,"data":
            {k:obj.get(k) for k in ("id","kind","solved","refuted","parent","liveAgents","proofFile","statement","stmt")}
            if isinstance(obj,dict) else None}
    paths=TARGETS+["reductions/"+STEP+".R1.lean","proofs/"+STEP+".R1.H2.lean",
                   "reductions/"+BASE+".R3.H1.R1.lean","proofs/"+BASE+".R3.H1.lean"]
    for name,extra in [("queue",{}),("pending",{"by":"no-author-"})]:
        args={"view":"earliest","paths":",".join(paths),**extra}
        code,obj,meta=visit(name,api+name+"?"+urlencode(args))
        valid=code==200 and isinstance(obj,dict) and isinstance(obj.get("earliest"),dict)
        all_ok &= valid
        report[name]={"valid":valid,"observed":meta["end"],"http":code,"body":obj}
    save("production-reviewed.json",report)
    print("SITE_ORIGINALS",json.dumps(report,separators=(",",":")),flush=True)
    if not all_ok: raise SystemExit("At least one exact original source remained unresolved.")


if __name__=="__main__":
    replay()
    production()
