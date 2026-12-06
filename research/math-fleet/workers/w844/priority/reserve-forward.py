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

secondary = json.loads((folder / "eight-components-post0155-delta.json").read_text(encoding="utf-8"))
assert secondary["search_complete"] and len(secondary["results"]) == 24
for row in secondary["results"]:
    assert row["complete"]
    cached_paths[(row["number"], row["before"]["head"], row["before"]["base"])] = row["paths"]

# Reuse complete immutable PR file maps through the later joint clearance.
# The live GraphQL roster is still traversed from its original cutoff.
for receipt in approval["joint_file_maps"]:
    relative = (folder / receipt["file"]).relative_to(repo).as_posix()
    assert git("rev-parse", "HEAD:" + relative) == receipt["blob"]
    source = json.loads((folder / receipt["file"]).read_text(encoding="utf-8"))
    assert source["complete"] and len(source["results"]) == receipt["count"]
    assert source["path_pairs"] == receipt["files"]
    for row in source["results"]:
        before, after = row["before"], row["after"]
        assert row["complete"] and before["head"] == after["head"] and before["base"] == after["base"]
        assert before["changed"] == after["changed"] == len(row["paths"])
        cached_paths[row["number"], before["head"], before["base"]] = row["paths"]

def inspect_head_tree(pr, reason):
    """Resolve a failing GitHub file list against its immutable commit's entire target directories."""
    worktree = Path("updated-batch-heads.git")
    if not worktree.exists():
        subprocess.run(["git", "init", "--quiet", "--bare", str(worktree)], check=True)
        subprocess.run(["git", "-C", str(worktree), "remote", "add", "origin",
                        "https://github.com/lefttosolve2/open-math-agents.git"], check=True)
    sha = pr["headRefOid"]
    if not re.fullmatch("[a-f0-9]{40}", sha or ""):
        raise ValueError("missing immutable PR head " + str(pr["number"]))
    prefix = ["git", "-C", str(worktree)]
    for attempt in range(3):
        received = subprocess.run([*prefix, "fetch", "--quiet", "--no-tags", "--depth=1",
                                   "--filter=blob:none", "origin", sha], capture_output=True, text=True)
        if received.returncode == 0:
            break
        if attempt == 2:
            raise RuntimeError("cannot fetch PR " + str(pr["number"]) + " at " + sha + ": " + received.stderr[-600:])
        time.sleep(1 + attempt)
    verified = subprocess.check_output([*prefix, "rev-parse", "FETCH_HEAD"], text=True).strip()
    assert verified == sha, (pr["number"], sha, verified)
    tree = subprocess.check_output([*prefix, "rev-parse", sha + "^{tree}"], text=True).strip()
    names = subprocess.check_output([*prefix, "ls-tree", "-r", "-z", "--name-only", sha, "--", "proofs", "reductions"])
    paths = [p.decode("utf-8", errors="surrogateescape") for p in names.split(bytes([0])) if p]
    hits = helpers["relevant"](paths)
    assert not hits, (pr["number"], sha, hits)
    return {"number": pr["number"], "head": sha, "base": pr["baseRefOid"],
            "tree": tree, "observed_paths": len(paths), "matches": hits, "reason": reason}


def rest_recent(cutoff, through, summary):
    """Read a closed time range in small, complete REST search windows; recover full metadata for batches."""
    base = "/repos/lefttosolve2/open-math-agents"
    def stamp(second):
        return datetime.datetime.fromtimestamp(second, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    def search(a, b, page):
        query = "repo:lefttosolve2/open-math-agents is:pr updated:" + stamp(a) + ".." + stamp(b)
        for attempt in range(3):
            try:
                result = helpers["github"]("/search/issues",
                    {"q": query, "sort": "updated", "order": "desc", "per_page": 100, "page": page})
                if result.get("incomplete_results"):
                    raise RuntimeError("GitHub returned an incomplete search window")
                return result
            except helpers["urllib"].error.HTTPError as error:
                if error.code not in (403, 429) or attempt == 2:
                    raise
                delay = max(2, min(65, int(error.headers.get("x-ratelimit-reset", time.time() + 4)) - int(time.time()) + 1))
                time.sleep(delay)
        raise RuntimeError("REST search did not return a complete window")
    windows = [(a, min(a + 899, through)) for a in range(cutoff, through + 1, 900)]
    while windows:
        a, b = windows.pop(0)
        first = search(a, b, 1)
        count = first["total_count"]
        if count > 900:
            assert a < b, "too many PR updates in a single second"
            mid = (a + b) // 2
            windows[0:0] = [(a, mid), (mid + 1, b)]
            continue
        rows = {item["number"]: item for item in first["items"]}
        for page in range(2, (count + 99) // 100 + 1):
            for item in search(a, b, page)["items"]:
                rows[item["number"]] = item
        if len(rows) != count:
            # A moving PR can leave this range between pages; a smaller window obtains a coherent inventory.
            if a == b:
                raise RuntimeError("REST roster changed inside its terminal one-second window")
            mid = (a + b) // 2
            windows[0:0] = [(a, mid), (mid + 1, b)]
            continue
        summary["rest_windows"].append({"from": stamp(a), "to": stamp(b), "complete": len(rows)})
        for item in rows.values():
            if item["state"] != "open" and not item["pull_request"].get("merged_at"):
                continue
            row = {"number": item["number"], "updatedAt": item["updated_at"], "title": item["title"],
                   "bodyText": item.get("body") or ""}
            if re.search(r"\[batch\]", row["title"], re.I):
                detail = helpers["github"](base + "/pulls/" + str(row["number"]))
                if detail["state"] != "open" and not detail.get("merged_at"):
                    continue
                row.update(headRefOid=detail["head"]["sha"], baseRefOid=detail["base"]["sha"],
                           changedFiles=detail["changed_files"], title=detail["title"], bodyText=detail.get("body") or "")
            yield row


def recent_roster(cutoff, summary):
    query = """query($cursor:String,$n:Int!){repository(owner:"lefttosolve2",name:"open-math-agents"){
      pullRequests(states:[OPEN,MERGED],first:$n,after:$cursor,orderBy:{field:UPDATED_AT,direction:DESC}){
      pageInfo{hasNextPage endCursor} nodes{number updatedAt title bodyText headRefOid baseRefOid changedFiles}}}}"""
    started = int(time.time())
    after = None
    finished = False
    while not finished:
        page = None
        for size in (25, 8):
            try:
                response = helpers["gql"](query, cursor=after, n=size)
                page = response["data"]["repository"]["pullRequests"]
                break
            except (helpers["urllib"].error.URLError, RuntimeError, TimeoutError, KeyError, TypeError) as error:
                summary["graphql_recoveries"].append({"page_size": size, "detail": str(error)[:250]})
        if page is None:
            print("REST_ROSTER_RECOVERY", json.dumps(summary["graphql_recoveries"][-2:]), flush=True)
            yield from rest_recent(int(cutoff.timestamp()), int(time.time()), summary)
            break
        for pr in page["nodes"]:
            if datetime.datetime.fromisoformat(pr["updatedAt"].replace("Z", "+00:00")) < cutoff:
                finished = True
                break
            yield pr
        if finished or not page["pageInfo"]["hasNextPage"]:
            break
        after = page["pageInfo"]["endCursor"]
        assert after
    yield from rest_recent(started, int(time.time()), summary)


def fresh_changes():
    cutoff = datetime.datetime.fromisoformat(since)
    summary = {"updated_prs": 0, "batch_file_lists": 0, "reused_immutable_versions": 0,
               "tree_recoveries": [], "graphql_recoveries": [], "rest_windows": []}
    seen = set()
    for pr in recent_roster(cutoff, summary):
        batch = bool(re.search(r"\[batch\]", pr["title"], re.I))
        key = (pr["number"], pr["updatedAt"], pr.get("headRefOid") if batch else None,
               pr.get("baseRefOid") if batch else None, pr["title"], pr["bodyText"])
        if key in seen:
            continue
        seen.add(key)
        assert not helpers["pattern"].search(pr["title"] + " " + pr["bodyText"]), pr["number"]
        summary["updated_prs"] += 1
        if not re.search(r"\[batch\]", pr["title"], re.I):
            continue
        key = (pr["number"], pr["headRefOid"], pr["baseRefOid"])
        if key in cached_paths:
            names = [path for pair in cached_paths[key] for path in pair]
            assert not helpers["relevant"](names), pr["number"]
            summary["reused_immutable_versions"] += 1
        else:
            records = []
            try:
                if pr["changedFiles"] > 100:
                    raise RuntimeError("large immutable tree checked directly")
                for number in range(1, 22):
                    block = helpers["github"](
                        "/repos/lefttosolve2/open-math-agents/pulls/" + str(pr["number"]) + "/files",
                        {"per_page": 5, "page": number})
                    records.extend(block)
                    if len(block) < 5:
                        break
                if len(records) != pr["changedFiles"]:
                    raise RuntimeError("changed-file count differs")
                detail = helpers["github"]("/repos/lefttosolve2/open-math-agents/pulls/" + str(pr["number"]))
                if (detail["head"]["sha"], detail["base"]["sha"]) != (key[1], key[2]):
                    raise RuntimeError("PR changed during file lookup")
            except (helpers["urllib"].error.URLError, RuntimeError, TimeoutError) as exc:
                record = inspect_head_tree(pr, str(exc)[:120])
                summary["tree_recoveries"].append(record)
                print("IMMUTABLE_BATCH_TREE", json.dumps(record), flush=True)
            else:
                names = [name for row in records for name in (row["filename"], row.get("previous_filename")) if name]
                assert not helpers["relevant"](names), pr["number"]
        summary["batch_file_lists"] += 1
    return summary


def worker_check():
    helpers["workers"]()
    w=data["workers"]
    assert not w["path_hits"][target] and not w["content_hits"][target], "fresh worker claim exists"
    return {"refs":len(w["refs"]),"tracker_blobs":w["unique_tracker_blobs"]}

def inspect_desk(card):
    board = read_site("/api/desk/board", problem=target)
    assert isinstance(board.get("notes"), list), "desk response lacks its note inventory"
    reviewed = {str(item["id"]): item for item in approval.get("reviewed_desk_history", [])}
    rows = []
    unknown = []
    for note in board["notes"]:
        evidence = {key: note.get(key) for key in ("id", "at", "handle", "note")}
        digest = hashlib.sha256(json.dumps(evidence, sort_keys=True, ensure_ascii=False,
                                           separators=(",", ":")).encode("utf-8")).hexdigest()
        prior = reviewed.get(str(evidence["id"]), {})
        historical = (prior.get("sha256") == digest and prior.get("classification") == "mathematical_history"
                      and bool(prior.get("reason")))
        item = dict(evidence, sha256=digest, reviewed_as_history=historical)
        rows.append(item)
        if not historical:
            unknown.append(item)
    receipt = {"target": target, "observed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "team": board.get("team"), "live_agents": card["problem"]["liveAgents"], "notes": rows}
    print("DESK_OWNERSHIP_EVIDENCE", json.dumps(receipt, ensure_ascii=False), flush=True)
    # An ordinary note can be historical. Preserve its words for ownership or prior-completion review.
    # The reviewer can retain an exact immutable note as history, and newer notes still receive review.
    if unknown or receipt["team"] or receipt["live_agents"]:
        output = repo / "forward-desk-observation.json"
        output.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if receipt["team"] or receipt["live_agents"]:
        raise RuntimeError("current public desk team or live agent requires ownership review")
    if unknown:
        raise RuntimeError("unreviewed desk evidence was preserved; note presence alone does not establish a claim")
    return receipt


def read_all():
    jobs = {"workers":worker_check,"site":helpers["public"],"canonical":helpers["canonical"],"recent_prs":fresh_changes,
            "fork":lambda:helpers["scan_fork"]("tharunekam"),"donor":lambda:helpers["scan_fork"]("Wrosoly")}
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        futures={k:pool.submit(fn) for k,fn in jobs.items()}
        evidence={k:v.result() for k,v in futures.items()}
    previous_batch = data.get("w404_signed_batch")
    if isinstance(previous_batch, dict):
        observed = {key: previous_batch.get(key) for key in ("id", "files", "accepted", "state", "rejected")}
        observed["receipts"] = [{key: row.get(key) for key in ("seq", "path", "gitBlob", "state", "reason")}
                                for row in previous_batch.get("receipts", [])]
        evidence["signed_batch_719d13cd1d0c0900c95e3528"] = observed
        print("PRIOR_SIGNED_BATCH", json.dumps(observed), flush=True)
    assert not data["signed"]["earliest"] and not data["pending"]["earliest"]
    pending_all = helpers["site"]("/api/pending", view="earliest", paths=path, by="lefttosolve2")
    assert not pending_all["earliest"]
    evidence["second_pending_exclusion"] = pending_all
    card=data["cards"][target]
    desk_evidence = inspect_desk(card)
    assert not any(card["problem"][flag] for flag in ("solved","blocked","refuted","solution"))
    assert not data["fork_tharunekam"]["hits"][target] and not data["fork_Wrosoly"]["hits"][target]
    entry=data["canonical"]["paths"][target]
    assert not entry["target_tree_entry"] and approval["parent_blob"] in entry["prerequisite_entry"]
    evidence["site"] = {"card": card["problem"], "signed": data["signed"], "pending": data["pending"],
                        "desk": desk_evidence}
    evidence["canonical"] = entry
    for label, owner in (("fork", "tharunekam"), ("donor", "Wrosoly")):
        fork = data["fork_" + owner]
        evidence[label] = {"owner": owner, "heads": len(fork["refs"]),
                           "unique_proof_and_reduction_trees": fork["unique_proof_and_reduction_trees"],
                           "target_hits": fork["hits"][target]}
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
