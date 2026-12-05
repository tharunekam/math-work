"""Index exact prize-root file changes in two immutable all-author GitHub PR inventories."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import gzip
import json
import re
import subprocess
import time

def gh(*args):
    return subprocess.check_output(["gh","api",*args],timeout=100)

def api(path):
    return json.loads(gh("repos/tharunekam/math-work/"+path))

worker=Path("research/math-fleet/workers/w840/priority")
roster=json.loads((worker/"registered-cash-targets.json").read_bytes())
roots={r["id"] for r in roster["records"]}
assert len(roots)==64
def summarize(archive, archived_rows):
    with ZipFile(archive) as z, z.open(archived_rows) as raw, gzip.GzipFile(fileobj=raw) as stream:
        heads={}; changed=0; total=0
        hits={root:[] for root in sorted(roots)}
        for line in stream:
            row=json.loads(line)
            paths=row["paths"]; count=row["changed"]
            assert row["pr"] not in heads and len(paths)==len(set(paths))
            if count is None:
                # Both sides of every rename are retained in the full Git diff.
                if archived_rows=="current-changed-paths.jsonl.gz":
                    assert {194321:100795,194681:101539}.get(row["pr"])==len(paths)
                else: assert paths
            else: assert type(count) is int and len(paths)>=count>=0
            heads[row["pr"]]=[row["base"],row["head"]];total+=1;changed+=len(row["paths"])
            for path in set(row["paths"]):
                parts=path.split("/")
                if len(parts)!=2 or parts[0] not in ("proofs","reductions") or not parts[1].endswith(".lean"):continue
                root=re.split(r"\.R[1-9]\d*(?:\.|$)|\.disproof$",parts[1][:-5],maxsplit=1)[0]
                if root not in roots:continue
                hits[root].append({"pr":row["pr"],"base":row["base"],"head":row["head"],"path":path,"listed_paths":len(paths),"rename_aware_count":count})
    return {"heads":total,"changed_path_entries":changed,"families":hits}
def obtain(artifact,expect,path):
    record=api("actions/artifacts/"+str(artifact))
    assert not record["expired"] and record["digest"]=="sha256:"+expect
    data=gh("repos/tharunekam/math-work/actions/artifacts/"+str(artifact)+"/zip")
    assert sha256(data).hexdigest()==expect
    path.write_bytes(data)
def persistent(path,result):
    path.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    subprocess.run(["git","add","--sparse",str(path)],check=True)
    if subprocess.run(["git","diff","--cached","--quiet"]).returncode:
        subprocess.run(["git","commit","-m","Inspect exact prize-family paths in "+str(result["heads"])+" verified upstream PR heads"],check=True)
        for attempt in range(4):
            subprocess.run(["git","fetch","--no-tags","--deepen=40","origin","research/math-fleet/w840"],check=True)
            subprocess.run(["git","rebase","FETCH_HEAD"],check=True)
            if subprocess.run(["git","push","origin","HEAD:refs/heads/research/math-fleet/w840"]).returncode==0:break
        else:raise RuntimeError("concurrent update of the research worker")
    summary={p:{"pull_requests":len({x["pr"] for x in hits}),"exact":sorted({x["pr"] for x in hits if x["path"] in ("proofs/"+p+".lean","proofs/"+p+".disproof.lean")})} for p,hits in result["families"].items()}
    print("PRIZE_FAMILY_COVERAGE "+json.dumps({"heads":result["heads"],"coverage":summary,"complete":result["source_index_complete"]}),flush=True)
origin=15947588488
fingerprint="f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28"
obtain(origin,fingerprint,Path("baseline.zip"))
with ZipFile("baseline.zip") as z: earlier=json.loads(z.read("clearance.json"))
baseline=summarize("baseline.zip","current-changed-paths.jsonl.gz")
assert earlier["terminal_profiles"]["gaps"]==0 and baseline["heads"]==6464
baseline.update(interpretation="The presence of a path is a potential overlap. Inspect actual head and merge-base blobs for directory-wide replacements and deletions before deciding whether a live proof is competing.",index_run=47542558178,source_artifact=origin,source_digest=fingerprint,source_cutoff=earlier["terminal_profiles"]["check_end"],source_index_complete=True,scope=earlier["scope"])
persistent(worker/"prize-pr-index-6464.json",baseline)
current=api("actions/runs/47562665711")
if current["conclusion"]=="success":
    artifacts=api("actions/runs/47562665711/artifacts")["artifacts"]
    art=next(r for r in artifacts if r["name"].startswith("w840-all-upstream-pr-heads-"))
    obtain(art["id"],art["digest"].split(":")[1],Path("current.zip"))
    with ZipFile("current.zip") as z: meta=json.loads(z.read("coverage.json"))
    assert meta["complete_at_new_cutoff"] and meta["unresolved"]==0
    now=summarize("current.zip","verified-paths.jsonl.gz")
    assert meta["checked"]==now["heads"]
    now.update(index_run=47562665711,source_artifact=art["id"],source_digest=art["digest"],source_cutoff=meta["finished"],source_index_complete=True,roster=meta["roster"],recent_mergers_since=meta["recent_mergers_since"],scope="All open main pull requests and those merged in the preceding 24 hours with the terminal head delta verified.")
    persistent(worker/"prize-pr-index-current.json",now)
