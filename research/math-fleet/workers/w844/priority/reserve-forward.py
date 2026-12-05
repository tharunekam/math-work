"""Reserve the cleared four-slope prime-count problem on two new Git refs."""
import concurrent.futures
import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

repo = Path.cwd()
folder = repo / "research/math-fleet/workers/w844/priority"
approval = json.loads((folder / "forward-trap-release.json").read_text())
target = "OeisA247824.conjecture_2.R2.H2.R1.H1"
path = "proofs/" + target + ".lean"
assert approval["problem"] == target
# Use the same exact-path and tracker scanning functions as the durable preflight.
helpers = {}
audit_source = (folder / "audit.py").read_text().split("\ntasks={", 1)[0]
exec(compile(audit_source, "audit.py", "exec"), helpers)
helpers["IDS"] = [target]
helpers["names"] = {target.lower(): target}
helpers["pattern"] = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(target) +
                                r"(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b))", re.I)
data = helpers["result"]
for category, blob in approval["source_blobs"].items():
    raw = subprocess.check_output(["gh","api","repos/tharunekam/math-work/git/blobs/"+blob,
                                   "--header","Accept: application/vnd.github.raw+json"])
    check = json.loads(raw)
    if category == "open":
        assert check["complete_batch_paths"] and not check["unresolved"]
        assert check["membership_matches_count"]
        assert check["listed"] == check["count_after_refresh"], "open membership changed during enumeration"
        assert not any(target in str(row) for row in check["hits"] + check["title_and_recent_body_matches"])
        since = check["snapshot_start"]
    else:
        assert check["completed"], (category, check.get("error"))
        if category == "workers":
            assert not check["workers"]["path_hits"][target]
            assert not check["workers"]["content_hits"][target]
        elif category.startswith("fork:"):
            assert not check["fork_" + category.split(":")[1]]["hits"][target]
        elif category == "canonical":
            record = check["canonical"]["paths"][target]
            assert not record["target_tree_entry"]
            assert approval["parent_blob"] in record["prerequisite_entry"]

def git(*args, inp=None, env=None):
    return subprocess.check_output(["git","-C",str(repo),*args],input=inp,text=True,env=env).strip()

def fresh_changes():
    # Recheck each PR updated since the full inventory began, including recent merges.
    query = """query($cursor:String){repository(owner:"lefttosolve2",name:"open-math-agents"){
      pullRequests(states:[OPEN,MERGED],first:100,after:$cursor,orderBy:{field:UPDATED_AT,direction:DESC}){
      pageInfo{hasNextPage endCursor} nodes{number updatedAt title bodyText files(first:12){
      totalCount pageInfo{hasNextPage} nodes{path changeType}}}}}}"""
    cutoff = datetime.datetime.fromisoformat(since)
    after = None
    changed = 0
    while True:
        response = helpers["gql"](query,cursor=after)
        page = response["data"]["repository"]["pullRequests"]
        for pr in page["nodes"]:
            if datetime.datetime.fromisoformat(pr["updatedAt"].replace("Z","+00:00")) < cutoff:
                return changed
            assert not helpers["pattern"].search(pr["title"]+" "+pr["bodyText"]), pr["number"]
            files = pr["files"]
            assert files and files["nodes"] is not None
            records = files["nodes"]
            if files["pageInfo"]["hasNextPage"] or files["totalCount"] != len(records) or any(x["changeType"]=="RENAMED" for x in records):
                records = []
                for n in range(1,32):
                    block=helpers["github"]("/repos/lefttosolve2/open-math-agents/pulls/"+str(pr["number"])+"/files",{"per_page":100,"page":n})
                    records.extend(block)
                    if len(block)<100: break
                assert len(records)==files["totalCount"], pr["number"]
                names=[p for row in records for p in (row["filename"],row.get("previous_filename")) if p]
            else:
                names=[row["path"] for row in records]
            assert not helpers["relevant"](names), pr["number"]
            changed+=1
        if not page["pageInfo"]["hasNextPage"]: return changed
        after=page["pageInfo"]["endCursor"]
        assert after

def worker_check():
    helpers["workers"]()
    w=data["workers"]
    assert not w["path_hits"][target] and not w["content_hits"][target], "fresh worker claim exists"
    return {"refs":len(w["refs"]),"tracker_blobs":w["unique_tracker_blobs"]}

def read_all():
    jobs = {"workers":worker_check,"site":helpers["public"],"canonical":helpers["canonical"],"recent_prs":fresh_changes,
            "fork":lambda:helpers["scan_fork"]("tharunekam"),"donor":lambda:helpers["scan_fork"]("Wrosoly")}
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        futures={k:pool.submit(fn) for k,fn in jobs.items()}
        evidence={k:v.result() for k,v in futures.items()}
    assert not data["signed"]["earliest"] and not data["pending"]["earliest"]
    card=data["cards"][target]
    assert not card["desk_notes"] and not card["desk_team"] and not card["problem"]["liveAgents"]
    assert not any(card["problem"][flag] for flag in ("solved","blocked","refuted","solution"))
    assert not data["fork_tharunekam"]["hits"][target] and not data["fork_Wrosoly"]["hits"][target]
    entry=data["canonical"]["paths"][target]
    assert not entry["target_tree_entry"] and approval["parent_blob"] in entry["prerequisite_entry"]
    evidence["upstream"]=data["canonical"]["head"]
    evidence["personal_pending"]=data["pending"]["asOf"]
    return evidence

git("config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
git("config","user.name","github-actions[bot]")
guard="refs/heads/research/math-fleet/reservations/lefttosolve/"+target
with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    fresh=read_all()
    index_env=dict(os.environ,GIT_INDEX_FILE=str(Path(tmp)/"claim-index"))
    for attempt in range(4):
        refs=git("ls-remote","--heads","origin","refs/heads/research/math-fleet/w*")
        used=[int(m[1]) for line in refs.splitlines() if (m:=re.search(r"/w(\d+)$",line))]
        worker=f"w{max(used)+1:02d}"
        worker_ref="refs/heads/research/math-fleet/"+worker
        assert not git("ls-remote","--heads","origin",guard), "target reservation exists"
        git("fetch","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/main")
        base=git("rev-parse","FETCH_HEAD")
        git("read-tree",base,env=index_env)
        task={"worker":worker,"branch":worker_ref.removeprefix("refs/heads/"),"status":"IN_PROGRESS",
              "problem_id":target,"problem_url":"https://www.lefttosolve.com/p/"+target,"target":path,
              "claimed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"upstream":"lefttosolve2/open-math-agents:main",
              "upstream_base":fresh["upstream"],"registered_parent_blob":approval["parent_blob"],
              "scope":"The lower bound after 850 forward rank-trap iterations, for each of k=16,17,18,19.",
              "credit":{"reduction":"@Wrosoly #118922","counterexample":"Khai-Hoan Nguyen-Dang","conjecture":"Zhi-Wei Sun"},
              "prior_audit":approval,"fresh_checks":fresh}
        body=json.dumps(task,indent=2)+"\n"
        blob=git("hash-object","-w","--stdin",inp=body)
        rel=f"research/math-fleet/workers/{worker}/CLAIM.json"
        git("update-index","--add","--cacheinfo","100644",blob,rel,env=index_env)
        tree=git("write-tree",env=index_env)
        head=git("commit-tree",tree,"-p",base,"-m","A247824: claim the exact four-slope forward prime-count trap for "+worker)
        push=subprocess.run(["git","-C",str(repo),"push","--atomic","--force-with-lease="+guard+":","--force-with-lease="+worker_ref+":","origin",head+":"+guard,head+":"+worker_ref],capture_output=True,text=True)
        if push.returncode==0: break
        if git("ls-remote","--heads","origin",guard): raise RuntimeError("another worker reserved the target")
        if not git("ls-remote","--heads","origin",worker_ref): raise RuntimeError(push.stderr[-1200:])
    else: raise RuntimeError("worker-number contention persisted")
    back=git("ls-remote","--heads","origin",worker_ref,guard)
    assert sorted(line.split()[0] for line in back.splitlines())==[head,head]
    os.mkdir("post")
    os.chdir("post")
    helpers["workers"]()
    equality=data["workers"]
    for ref,_ in equality["path_hits"][target]:
        assert ref in ("refs/heads/workers/"+worker,"refs/heads/workers/reservations/lefttosolve/"+target), ("foreign path",ref)
    for hit in equality["content_hits"][target]:
        assert hit["blob"]==blob, ("simultaneous claim",hit)
    print("VERIFIED_ATOMIC_RESERVATION",worker,head,guard,flush=True)
