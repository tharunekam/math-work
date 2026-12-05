"""Verify the complete, corrected global PR population and archive its original bytes."""
from collections import Counter
from io import BytesIO
from pathlib import Path
import gzip,json,sys
from zipfile import ZipFile
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"sharpness"))
from archive_finset_receipts import gh,sha,publish

AID=15945541318
RUN=47549541689
JOB=145765820164
DIGEST="e76513fc094c66d32ac8863dc0ce3442bf6e25d75f1e96c70eefda00598de273"
HEAD="9a14d1a23aa4f480fe9595fd4f0c7aa56611bdaa"
PREFIX="research/math-fleet/workers/w241/next-census/evidence/"
meta=json.loads(gh("actions/artifacts/"+str(AID)))
job=json.loads(gh("actions/jobs/"+str(JOB)))
assert meta["digest"]=="sha256:"+DIGEST and meta["workflow_run"]["head_sha"]==HEAD and meta["workflow_run"]["id"]==RUN
assert job["run_id"]==RUN and job["conclusion"]=="success" and job["status"]=="completed"
raw=gh("actions/artifacts/"+str(AID)+"/zip")
assert len(raw)==meta["size_in_bytes"] and sha(raw)==DIGEST
with ZipFile(BytesIO(raw)) as arc:
    assert arc.namelist()==["state.json.gz"] and arc.testzip() is None
    packed=arc.read("state.json.gz")
s=json.loads(gzip.decompress(packed))
assert s["open_stage"]==7 and s["direct_stage"]==7 and s["direct_full_coverage"] and s["open_error"] is None
assert s["baseline_commit"]=="b773f537bab81e42015399d19a4eac5b166e033b" and s["baseline_merged_since"]=="2026-12-03T00:00:00Z"
for owner,count in [("lefttosolve2",45656),("tharunekam",0)]:
    population=s["direct_population"][owner];records=s["records"][owner]
    assert population["provider_open"]==population["inventoried_open"]==count
    assert sum(row[0]=="OPEN" for row in records.values())==count and not population["missing_oids"]
    assert not s["direct_todo"][owner] and not s["open_scans"][owner]["repeat_ids"]
    assert all(row[1] and len(row[1])==40 for row in records.values() if row[0] in ("OPEN","MERGED"))
windows={}
for key,scope in s["scopes"].items():
    if scope["todo"] or not scope.get("completed"):raise ValueError("an initial or final update window did not close")
    ranges=sorted(scope["complete_windows"])
    if not ranges or ranges[0][0]!=scope["from"] or ranges[-1][1]!=scope["through"]:raise ValueError("incomplete update domain")
    from datetime import datetime,timedelta
    for left,right in zip(ranges,ranges[1:]):
        if datetime.fromisoformat(left[1])+timedelta(seconds=1)!=datetime.fromisoformat(right[0]):
            raise ValueError("gap or overlap between independent closed timestamp windows")
    if any(len(row[3])!=64 or row[2]<0 for row in ranges):raise ValueError("unverified interval record")
    windows[key]={"count":len(ranges),"from":scope["from"],"through":scope["through"],"sum_of_window_results":sum(row[2] for row in ranges)}
out={"artifact":AID,"run":RUN,"job":JOB,"worker":HEAD,"archive_sha256":DIGEST,"bytes":len(raw),
     "state_gzip_sha256":sha(packed),"baseline":s["baseline_commit"],"merged_baseline_since":s["baseline_merged_since"],
     "complete":True,"validated_update_windows":windows,"populations":s["direct_population"],"record_counts":{o:dict(Counter(r[0] for r in rs.values())) for o,rs in s["records"].items()},
     "checked":s["open_last"],"confirmed_gone":s.get("no_longer_public",{}),
     "scope":"Public fork and upstream OPEN population, original recent-merge baseline and every subsequent complete update window. All active head OIDs resolved. Prior unavailable PR retained with independent issue and pull 404s."}
files={PREFIX+"global-1748-official.zip":raw,PREFIX+"global-1748.json":(json.dumps(out,indent=2)+"\n").encode()}
publish(files,prefix=PREFIX,message="Erdos107 H2: archive definitive 45,656-open upstream census, reconciled recent merges and actual Git head identities; 0 sorry")
print("Verified public census",out["record_counts"],out["checked"])
