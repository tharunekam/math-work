"""Reserve the cleared four-slope prime-count problem on two new Git refs."""
import concurrent.futures
import contextlib
import datetime
import hashlib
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

def read_site(endpoint, **query):
    url = "https://www.lefttosolve.com" + endpoint
    if query:
        url += "?" + helpers["urllib"].parse.urlencode(query)
    request = helpers["urllib"].request.Request(url, headers={
        "User-Agent": "math-work-proof-priority-audit/1.0", "Accept": "application/json"})
    with helpers["urllib"].request.urlopen(request, timeout=30) as response:
        return json.load(response)

helpers["site"] = read_site
helpers["IDS"] = [target]
helpers["names"] = {target.lower(): target}
helpers["pattern"] = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(target) +
                                r"(?:(?=\.R[0-9]+\.lean\b)|(?![A-Za-z0-9_]|\.(?:R\d|H\d|variants\b)))", re.I)
data = helpers["result"]
blob = approval["clearance_blob"]
raw = subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/git/blobs/" + blob,
                               "--header", "Accept: application/vnd.github.raw+json"])
clearance = json.loads(raw)
assert clearance["complete_for_snapshot"]
assert target in clearance["target_ids"]
assert not clearance["conflicts_in_checked_versions"]
since = clearance["final_delta"]["latest_search"]["observed"]

def git(*args, inp=None, env=None):
    return subprocess.check_output(["git","-C",str(repo),*args],input=inp,text=True,env=env).strip()

cache_bytes = (folder / "eight-components-post0028-delta.json").read_bytes()
# Checked-in text is normalized by Git even when the Windows worktree uses CRLF.
cache_bytes = cache_bytes.replace(b"\r\n", b"\n")
assert hashlib.sha256(cache_bytes).hexdigest() == approval["recent_delta_sha256"]
archived = json.loads(cache_bytes)
assert archived["complete"] and len(archived["results"]) == 88
cached_paths = {(row["number"], row["before"]["head"], row["before"]["base"]): row["paths"]
                for row in archived["results"] if row["complete"]}
assert len(cached_paths) == 88

def fresh_changes():
    query = """query($cursor:String){repository(owner:"lefttosolve2",name:"open-math-agents"){
      pullRequests(states:[OPEN,MERGED],first:100,after:$cursor,orderBy:{field:UPDATED_AT,direction:DESC}){
      pageInfo{hasNextPage endCursor} nodes{number updatedAt title bodyText headRefOid baseRefOid}}}}"""
    cutoff = datetime.datetime.fromisoformat(since)
    after = None
    changed = 0
    batches = 0
    reused = 0
    while True:
        response = helpers["gql"](query, cursor=after)
        page = response["data"]["repository"]["pullRequests"]
        for pr in page["nodes"]:
            if datetime.datetime.fromisoformat(pr["updatedAt"].replace("Z", "+00:00")) < cutoff:
                return {"updated_prs": changed, "batch_file_lists": batches, "reused_immutable_versions": reused}
            assert not helpers["pattern"].search(pr["title"] + " " + pr["bodyText"]), pr["number"]
            if re.search(r"\[batch\]", pr["title"], re.I):
                key = (pr["number"], pr["headRefOid"], pr["baseRefOid"])
                if key in cached_paths:
                    names = [path for pair in cached_paths[key] for path in pair]
                    assert not helpers["relevant"](names), pr["number"]
                    reused += 1
                    batches += 1
                    changed += 1
                    continue
                records = []
                for number in range(1, 601):
                    block = helpers["github"](
                        "/repos/lefttosolve2/open-math-agents/pulls/" + str(pr["number"]) + "/files",
                        {"per_page": 5, "page": number})
                    records.extend(block)
                    if len(block) < 5:
                        break
                else:
                    raise RuntimeError("batch file list exceeded GitHub's complete 3000-file limit")
                names = [name for row in records
                         for name in (row["filename"], row.get("previous_filename")) if name]
                assert not helpers["relevant"](names), pr["number"]
                batches += 1
            changed += 1
        if not page["pageInfo"]["hasNextPage"]:
            return {"updated_prs": changed, "batch_file_lists": batches, "reused_immutable_versions": reused}
        after = page["pageInfo"]["endCursor"]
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
    pending_all = helpers["site"]("/api/pending", view="earliest", paths=path, by="lefttosolve2")
    assert not pending_all["earliest"]
    evidence["second_pending_exclusion"] = pending_all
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
with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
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
    own_refs = {"refs/heads/workers/" + worker,
                "refs/heads/workers/reservations/lefttosolve/" + target}
    foreign_paths = [row for row in equality["path_hits"][target] if row[0] not in own_refs]
    foreign_claims = [hit for hit in equality["content_hits"][target] if hit["blob"] != blob]
    if foreign_paths or foreign_claims:
        task["status"] = "YIELDED"
        task["yielded_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        task["concurrent_paths"] = foreign_paths
        task["concurrent_claims"] = foreign_claims
        released_blob = git("hash-object", "-w", "--stdin", inp=json.dumps(task, indent=2) + "\n")
        git("update-index", "--add", "--cacheinfo", "100644", released_blob, rel, env=index_env)
        released_tree = git("write-tree", env=index_env)
        released_head = git("commit-tree", released_tree, "-p", head, "-m",
                            "A247824: yield a concurrent forward-trap claim before proof work")
        git("push", "--atomic", "--force-with-lease=" + guard + ":" + head,
            "--force-with-lease=" + worker_ref + ":" + head, "origin",
            released_head + ":" + worker_ref, ":" + guard)
        print("YIELDED_ATOMIC_RESERVATION", worker, released_head, flush=True)
        raise SystemExit(3)
    print("VERIFIED_ATOMIC_RESERVATION", worker, head, guard, flush=True)
