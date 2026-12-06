"""Recover immutable changed paths from the earlier census and compare both later rosters."""
from hashlib import sha256
from io import BytesIO
import gzip
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

result = Path(sys.argv[1]); result.mkdir(exist_ok=True)
inputs = json.loads(Path(__file__).with_name("inputs.json").read_bytes())

def original(spec):
    path = "repos/tharunekam/math-work/actions/artifacts/"+str(spec["id"])
    meta = json.loads(subprocess.check_output(["gh","api",path]))
    assert meta["workflow_run"]["id"]==spec["run"] and meta["digest"]==spec["digest"]
    data = subprocess.check_output(["gh","api",path+"/zip"])
    assert len(data)==spec["size_in_bytes"] and "sha256:"+sha256(data).hexdigest()==spec["digest"]
    archive = ZipFile(BytesIO(data))
    assert archive.testzip() is None
    return archive

def member(archive,name):
    matches=[p for p in archive.namelist() if Path(p).name==name]
    assert len(matches)==1, (name,archive.namelist())
    return archive.read(matches[0])

cache,delta,population=[original(s) for s in inputs["archives"]]
old_report=json.loads(member(cache,"clearance.json"))["terminal_profiles"]
assert old_report["all_listed"]==old_report["checked"]==6464 and old_report["gaps"]==0
rows=[json.loads(l) for l in gzip.decompress(member(cache,"current-changed-paths.jsonl.gz")).splitlines()]
assert len(rows)==len({x["pr"] for x in rows})==6464
snapshot=json.loads(gzip.decompress(member(population,"lefttosolve2-census.json.gz")))
assert snapshot["observed_open"]==51499 and snapshot["provider_open"]==51500
now={str(k):dict(v) for k,v in snapshot["records"].items()}
recent=json.loads(member(delta,"w245-full-roster.json"))
report=json.loads(member(delta,"w245-final-release.json"))
for op in ("initial","final"):
    for pr,v in recent[op].items():
        k=str(pr)
        if k not in now or now[k]["updatedAt"]<=v["updatedAt"]:
            now[k]=dict(v)
paths=set(inputs["paths"])
old_matches={};exact={};changed=[];outside=[]
for row in rows:
    key=str(row["pr"]); names=row["paths"]
    assert len(set(names))==len(names) and all(isinstance(x,str) for x in names)
    if row["changed"] is not None:
        assert len(names)>=row["changed"]>=0
    picked=sorted(set(names)&paths)
    if picked:
        old_matches[key]={"paths":picked,"head":row["head"],"base":row["base"]}
    latest=now.get(key)
    if latest is None:
        outside.append(key);continue
    if latest["headRefOid"]!=row["head"]:
        changed.append(key);continue
    exact[key]={"head":row["head"],"original_base":row["base"],"reported_base":latest.get("baseRefOid"),"state":latest["state"],"wanted_paths":picked,"path_count":len(names)}
missing={k:v["headRefOid"] for k,v in now.items() if k not in exact}
summary={"prior_full_file_rows":len(rows),"prior_cutoff":old_report["check_end"],"newer_population_seen":len(snapshot["records"]),"newer_population_known_gap":1,"w245_delta_at":report["finished"],"w245_observed_updated":len(recent["initial"]),"combined_observed":len(now),"old_exact_head_count":len(exact),"old_heads_changed":len(changed),"old_rows_outside_combined_scope":len(outside),"remaining_head_versions":len(missing),"all_prior_matches":old_matches,"matches_at_equal_heads":{k:v for k,v in exact.items() if v["wanted_paths"]},"source_archives":inputs["archives"],"frozen_scope_complete":False}
assert len(rows)==len(exact)+len(changed)+len(outside)
assert len(now)==len(exact)+len(missing)
for name,record in [("equal-heads",exact),("remaining-heads",missing)]:
    (result/(name+".json.gz")).write_bytes(gzip.compress(json.dumps(record,separators=(",",":"),sort_keys=True).encode(),mtime=0))
(result/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print("VERIFIED_ROSTER_OVERLAP",json.dumps(summary,separators=(",",":")),flush=True)
