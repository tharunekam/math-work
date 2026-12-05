"""Read the claim-time delta for W68's four candidate roots. All service requests are read-only."""
import argparse
import datetime as dt
import hashlib
import http.client
import importlib.util
import sqlite3
import subprocess
import json
import os
from pathlib import Path
import re
import sys
import time
import tempfile
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import ZipFile

UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
REPOS = (UPSTREAM, FORK)
TARGETS = ("Erdos687.erdos_687.parts.i", "wp-birch-and-swinnerton-dyer-conjecture",
           "mo-261700", "mo-450397")
SINCE = "2026-12-05T02:38:46Z"
NATIVE_SHA = "247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91"
OID = re.compile(r"[0-9a-f]{40}")
FILES = re.compile(r"reductions/(" + "|".join(map(re.escape, TARGETS)) + r")\.R[1-9][0-9]*\.lean")
LITERAL = {f"{d}/{t}.lean" for d in ("proofs", "statements") for t in TARGETS}
FIELDS = "id number state baseRefName baseRefOid headRefOid mergedAt mergeCommit{oid} changedFiles"
INVENTORY = """query($owner:String!,$after:String){
 repository(owner:$owner,name:"open-math-agents"){pullRequests(first:100,after:$after,
 orderBy:{field:UPDATED_AT,direction:DESC}){nodes{FIELDS updatedAt}
 pageInfo{hasNextPage endCursor}}}}""".replace("FIELDS", FIELDS)
DIFFS = """query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{FIELDS
 files(first:25){nodes{path changeType} pageInfo{hasNextPage}}}}}""".replace("FIELDS", FIELDS)
RECHECK = """query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{FIELDS}}}""".replace("FIELDS", FIELDS)


class Incomplete(Exception):
    pass


def now():
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def date(s):
    if not isinstance(s, str):
        raise Incomplete("missing UTC timestamp")
    value = dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
    if value.tzinfo is None:
        raise Incomplete("missing time zone")
    return value


def oid(s):
    if not isinstance(s, str) or not OID.fullmatch(s):
        raise Incomplete("invalid Git object ID")
    return s


def relevant(path):
    return path in LITERAL or FILES.fullmatch(path) is not None


def require(test, message):
    if not test:
        raise Incomplete(message)


class GitHub:
    def __init__(self, token, limit, seconds, pace):
        self.token = token
        self.left = limit
        self.used = 0
        self.deadline = time.monotonic() + seconds
        self.next = 0
        self.pace = pace

    def reserve(self):
        delay=max(0.0,self.next-time.monotonic())
        require(self.left>0 and time.monotonic()+delay+1<self.deadline,
                "request or time budget exhausted; retry from a fresh tail")
        time.sleep(delay)
        self.left-=1
        self.used+=1
        self.next=time.monotonic()+self.pace

    def request(self, path, query=None):
        data = None if query is None else json.dumps(query).encode()
        headers = {"User-Agent": "math-work-w68-claim-tail", "Accept": "application/vnd.github+json"}
        if self.token:
            headers["Authorization"] = "Bearer " + self.token
        if data:
            headers["Content-Type"] = "application/json"
        req = Request("https://api.github.com/" + path, data=data, headers=headers)
        for attempt in range(4):
            self.reserve()
            try:
                with urlopen(req, timeout=min(35, self.deadline-time.monotonic())) as r:
                    result = json.load(r)
                    if r.headers.get("X-RateLimit-Remaining") == "0":
                        self.next = max(self.next, time.monotonic() +
                                        max(0, float(r.headers["X-RateLimit-Reset"])-time.time()+1))
                    return result
            except HTTPError as exc:
                try:detail=exc.read(512).decode(errors="replace")
                except (http.client.IncompleteRead,OSError):detail="incomplete response body"
                retry = exc.headers.get("Retry-After")
                if retry and not retry.isdigit():
                    import email.utils
                    retry = max(0, email.utils.parsedate_to_datetime(retry).timestamp()-time.time())
                reset = exc.headers.get("X-RateLimit-Reset")
                exhausted = exc.headers.get("X-RateLimit-Remaining") == "0"
                limited = exc.code == 429 or (exc.code == 403 and
                          (retry is not None or exhausted or "rate limit" in detail.lower()))
                if not limited and exc.code not in (500, 502, 503, 504):
                    raise Incomplete(f"GitHub {exc.code}: {detail[:160]}") from exc
                delay = max(2**attempt, float(retry or 0),
                            float(reset)-time.time()+1 if exhausted and reset else 0,
                            60 if limited and not retry and not (exhausted and reset) else 0)
                self.next = max(self.next, time.monotonic()+delay)
            except (http.client.IncompleteRead,json.JSONDecodeError,URLError,TimeoutError,ConnectionError) as exc:
                self.next = max(self.next, time.monotonic()+2**attempt)
                if attempt == 3:
                    raise Incomplete(f"{path}: {type(exc).__name__}: {exc}") from exc
        raise Incomplete("GitHub retries exhausted")

    def graphql(self, query, **variables):
        r = self.request("graphql", {"query": query, "variables": variables})
        if r.get("errors"):
            raise Incomplete("GraphQL error: " + str(r["errors"])[:230])
        return r["data"]


def revision(row):
    require(row.get("state") in {"OPEN", "CLOSED", "MERGED"} and row.get("id")
            and type(row["number"]) is int and row["number"] > 0, "malformed PR metadata")
    head = oid(row["headRefOid"])
    merged = row.get("mergeCommit") or {}
    if row["state"] == "MERGED":
        oid(merged.get("oid"))
        date(row["mergedAt"])
    return (row["state"], head, oid(row["baseRefOid"]), row["baseRefName"],
            merged.get("oid") if row["state"] == "MERGED" else None)


def recent(api, repo, since, result, errors=None):
    seen, cursor, previous = set(), None, None
    while True:
        p = api.graphql(INVENTORY, owner=repo.split("/")[0], after=cursor)["repository"]["pullRequests"]
        rows, info = p["nodes"], p["pageInfo"]
        require(isinstance(rows, list) and type(info["hasNextPage"]) is bool, "invalid PR page")
        for row in rows:
            require(isinstance(row, dict), "malformed PR inventory row")
            updated = date(row["updatedAt"])
            require(previous is None or updated <= previous, "PR traversal changed order")
            previous = updated
            if updated < since:
                return result
            key = (repo, row.get("number"))
            require(key not in result, "duplicate PR during updated traversal")
            try:
                revision(row)
            except (Incomplete, KeyError, TypeError, ValueError) as exc:
                if errors is None:
                    raise
                errors.append({"scope": repo + "/pulls", "number": row.get("number"),
                               "unresolved": str(exc)})
                continue
            result[key] = row
        if not info["hasNextPage"]:
            return result
        cursor = info["endCursor"]
        require(rows and cursor and cursor not in seen, "invalid or repeated PR cursor")
        seen.add(cursor)


def branches(api, repo, out):
    page = 1
    while True:
        rows = api.request(f"repos/{repo}/branches?" + urlencode({"per_page": 100, "page": page}))
        require(isinstance(rows, list) and len(rows) <= 100, "invalid branch page")
        for row in rows:
            name = row["name"]
            require(isinstance(name, str) and name and name not in out, "duplicate or invalid branch name")
            out[name] = oid(row["commit"]["sha"])
        if len(rows) < 100:
            require("main" in out, "fork main is missing")
            return out
        page += 1


def canonical(api):
    row = api.request(f"repos/{UPSTREAM}/git/ref/heads/main")
    require(row.get("ref") == "refs/heads/main" and row["object"]["type"] == "commit", "bad main ref")
    return oid(row["object"]["sha"])


def snapshot(api):
    prs, refs, errors = {}, {}, []
    for repo in REPOS:
        try:
            recent(api, repo, date(SINCE), prs, errors)
        except (Incomplete, KeyError, TypeError, ValueError, OSError) as exc:
            errors.append({"scope": repo + "/pulls", "unresolved": str(exc)})
    try:
        branches(api, FORK, refs)
    except (Incomplete, KeyError, TypeError, ValueError, OSError) as exc:
        errors.append({"scope": "fork/branches", "unresolved": str(exc)})
    try:
        main = canonical(api)
    except (Incomplete, KeyError, TypeError, ValueError, OSError) as exc:
        errors.append({"scope": "upstream/main", "unresolved": str(exc)})
        main = None
    return prs, refs, main, errors


def shape(s):
    prs, refs, main, _ = s
    return ({k: revision(v) for k,v in prs.items()}, refs, main)


class CertifiedTrees:
    """Use the exact bounded audit's immutable directory entries, including cached absences."""
    def __init__(self,api,db,scope,fetch,helper):
        self.api,self.db,self.scope,self.fetch,self.helper=api,db,scope,fetch,helper
        self.hits=0
        self.fetched=0

    def get(self,repo,kind,tree_id):
        tree_id=oid(tree_id)
        row=self.db.execute("SELECT data FROM trees WHERE kind=? AND oid=?",(kind,tree_id)).fetchone()
        if row:
            self.hits+=1
            return json.loads(row[0])
        self.api.reserve()
        try:
            values,reason=self.fetch(self.helper,repo.split("/")[0],[tree_id],kind,self.scope,
                                     timeout=max(1,min(45,int(self.api.deadline-time.monotonic()))))
        except (ValueError,RuntimeError,OSError,subprocess.SubprocessError) as exc:
            raise Incomplete(f"native {kind} tree {tree_id}: {exc}") from exc
        require(tree_id in values,f"native {kind} tree {tree_id}: {reason or 'object missing'}")
        value=values[tree_id]
        with self.db:self.db.execute("INSERT INTO trees VALUES (?,?,?)",(kind,tree_id,json.dumps(value)))
        self.fetched+=1
        return value

    def targets(self,repo,root):
        directories=self.get(repo,"root",root)
        require(set(directories)=={"proofs","reductions","statements"},"incomplete certified root")
        hits={}
        for kind,tree_id in directories.items():
            if tree_id is not None:
                matches=self.get(repo,kind,tree_id)
                for path,entry in matches.items():
                    require(path.startswith(kind+"/") and relevant(path) and isinstance(entry,dict)
                            and entry.get("mode") and oid(entry.get("object")), "invalid certified target")
                hits.update(matches)
        return hits


def certified_cache(api,cache_path,scope_path,source,initial):
    audit_path=Path(__file__).resolve().parent.parent/"eligibility/audit.py"
    spec=importlib.util.spec_from_file_location("bounded_eligibility",audit_path)
    audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
    scope_sha=audit.digest(scope_path)
    prior=source/"research/math-fleet/workers/w67/preflight"
    census=audit.module(prior/"parallel/census.py")
    scope=census.Cohort(scope_path,scope_sha)
    require(scope.canonical==initial["canonical_main"] and set(scope.targets)==set(TARGETS),"tail scope differs")
    db=sqlite3.connect(cache_path.resolve().as_uri()+"?mode=rw",uri=True)
    try:
        key=json.dumps([1,NATIVE_SHA,scope_sha])
        require(db.execute("SELECT value FROM spec").fetchall()==[(key,)],"tail cache scope differs")
        return CertifiedTrees(api,db,scope,audit.fetch_trees,census.load_helper(prior/"pr_paths.py"))
    except Exception:
        db.close()
        raise


def tree_targets(api, repo, commit, cache):
    record = api.request(f"repos/{repo}/git/commits/{commit}")
    require(record.get("sha") == commit, "pinned commit identity mismatch")
    root = oid(record["tree"]["sha"])
    certified=getattr(api,"certified",None)
    if certified is not None:
        return certified.targets(repo,root)
    def tree(ident, directory):
        key = (ident, directory)
        if key not in cache:
            obj = api.request(f"repos/{repo}/git/trees/{ident}")
            require(obj.get("sha") == ident and obj.get("truncated") is False and
                    isinstance(obj["tree"], list), "incomplete or wrong pinned Git tree")
            if directory:
                relevant_entries = [e for e in obj["tree"] if relevant(directory + "/" + e["path"])]
            else:
                relevant_entries = [e for e in obj["tree"] if e["path"] in ("proofs","reductions","statements")]
            cache[key] = relevant_entries
        return cache[key]

    hits = {}
    for d in tree(root, ""):
        dirname = d["path"]
        require(d["type"] == "tree", "source directory is not a tree")
        for item in tree(oid(d["sha"]), dirname):
            require(item["type"] == "blob", "candidate path is not a blob")
            hits[dirname + "/" + item["path"]] = {"mode": item["mode"], "object": oid(item["sha"])}
    return hits

def native_input(path, summary_path, expected_summary_hash):
    with path.open("rb") as f:
        require(hashlib.file_digest(f, "sha256").hexdigest() == NATIVE_SHA, "wrong native archive")
    raw = summary_path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected_summary_hash, "wrong initial summary")
    summary = json.loads(raw)
    require(len(summary["targets"]) == len(TARGETS) and set(summary["targets"]) == set(TARGETS),
            "initial summary has different targets")
    require(date(summary["native_started"]) >= date(SINCE), "tail starts after native census")
    require(summary["status"] == "INITIAL_SNAPSHOT_ONLY", "unexpected initial summary")
    entries = summary["canonical_entries"]
    require(isinstance(entries, dict) and all(relevant(path) and isinstance(value, dict)
            and value.get("mode") and oid(value.get("object")) for path,value in entries.items()),
            "invalid initial canonical target map")
    prs, branches_seen = set(), {}
    with ZipFile(path) as z:
        members = [n for n in z.namelist() if n.rsplit("/", 1)[-1] == "git-observations.jsonl"]
        require(len(members) == 1, "native observation stream missing or ambiguous")
        with z.open(members[0]) as f:
            for line in f:
                stream, label, version, _, _ = json.loads(line)
                owner, kind = stream.split("/", 1)
                if owner not in ("tharunekam", "lefttosolve2"):
                    raise Incomplete("unknown native host")
                if stream == "tharunekam/final/branches":
                    require(isinstance(label, str) and label.startswith("refs/heads/"),
                            "malformed native fork branch")
                    name = label.removeprefix("refs/heads/")
                    require(name not in branches_seen, "duplicate final native branch")
                    branches_seen[name] = oid(version)
                if kind in ("open", "open_delta", "merged", "merged_delta"):
                    state = "OPEN" if kind.startswith("open") else "MERGED"
                    require(type(label) is int and label > 0, "malformed native PR number")
                    prs.add((owner+"/open-math-agents", label, state, oid(version)))
    require(bool(prs) and "main" in branches_seen, "incomplete baseline observations")
    return summary, prs, branches_seen


def graph_file_rows(row):
    files = row["files"]
    require(isinstance(files["nodes"], list) and type(files["pageInfo"]["hasNextPage"]) is bool,
            "invalid changed-file page")
    if files["pageInfo"]["hasNextPage"] or any(f["changeType"] == "RENAMED" for f in files["nodes"]):
        return None
    out = []
    for f in files["nodes"]:
        require(f["changeType"] in ("ADDED","DELETED","MODIFIED","CHANGED","COPIED")
                and isinstance(f["path"], str) and f["path"], "unknown changed-file record")
        out.append((f["path"], f["changeType"], None))
    return out


def rest_files(api, repo, row):
    n = row["number"]
    count = row["changedFiles"]
    require(count <= 3000, "GitHub's 3000 changed-file ceiling requires a pinned Git diff")
    changes = []
    for page in range(1, (count+99)//100+1):
        data = api.request(f"repos/{repo}/pulls/{n}/files?per_page=100&page={page}")
        require(isinstance(data, list) and len(data) == min(100, count-100*(page-1)),
                "truncated REST changed-file page")
        for f in data:
            require(f.get("status") in ("added","removed","modified","renamed","copied","changed",
                                        "unchanged") and isinstance(f.get("filename"), str)
                    and f["filename"], "invalid REST file row")
            prior = f.get("previous_filename")
            if f["status"] == "renamed":
                require(isinstance(prior, str) and prior, "renamed file lacks previous filename")
            changes.append((f["filename"], f["status"].upper(), prior))
    return changes


def file_result(row, changes):
    require(type(row.get("changedFiles")) is int and len(changes) == row["changedFiles"] and
            len({f[0] for f in changes}) == len(changes), "incomplete or duplicated changed files")
    return {"method": "validated_pr_files", "changed_files": len(changes),
            "matches": [{"path": p, "change": kind, "previous": old} for p,kind,old in changes
                        if relevant(p) or (old is not None and relevant(old))]}


def check_files(api, work, results):
    for start in range(0, len(work), 25):
        batch = work[start:start+25]
        by_id = {r["id"]:(key, r) for key,r in batch}
        try:
            observed = api.graphql(DIFFS, ids=list(by_id))["nodes"]
            require(isinstance(observed, list) and len(observed) == len(by_id), "incomplete PR batch")
        except (Incomplete, KeyError, TypeError, ValueError) as exc:
            for key,r in batch:
                results[(key,revision(r))] = {"unresolved": str(exc)}
            continue
        rest_pending = {}
        for (key,r), actual in zip(batch, observed):
            dest = (key,revision(r))
            try:
                require(actual and actual.get("id") == r["id"] and revision(actual) == revision(r)
                        and actual["changedFiles"] == r["changedFiles"], "PR changed before file read")
                changes = graph_file_rows(actual)
                if changes is None:
                    changes = rest_files(api, key[0], r)
                    rest_pending[r["id"]] = (dest, r, file_result(r, changes))
                else:
                    results[dest] = file_result(r, changes)
            except (Incomplete, KeyError, TypeError, ValueError) as exc:
                results[dest] = {"unresolved": str(exc)}
        if rest_pending:
            try:
                checked = api.graphql(RECHECK, ids=list(rest_pending))["nodes"]
                require(isinstance(checked,list) and len(checked) == len(rest_pending),
                        "incomplete post-pagination revision read")
                for (node,(dest,r,result)), after in zip(rest_pending.items(),checked):
                    if (after and after.get("id") == node and revision(after) == revision(r) and
                            after["changedFiles"] == r["changedFiles"]):
                        results[dest] = result
                    else:
                        results[dest] = {"unresolved": "PR changed during file pagination"}
            except (Incomplete, KeyError, TypeError, ValueError) as exc:
                for dest, _, _ in rest_pending.values():
                    results[dest] = {"unresolved": str(exc)}


def run(api, initial, native, old_refs, passes):
    started = now()
    cutoff = date(initial["native_merge_cutoff"])
    results, tree_cache, commit_paths, history = {}, {}, {}, []
    before = snapshot(api)
    stable = False
    for pass_no in range(1, passes+1):
        prs, refs, main, read_errors = before
        work = []
        for key,r in prs.items():
            rev = revision(r)
            dest = (key,rev)
            if r["state"] == "CLOSED":
                results[dest] = {"method":"closed_unmerged"}
            elif r["state"] == "MERGED" and date(r["mergedAt"]) < cutoff:
                results[dest] = {"method":"merged_before_initial_cutoff"}
            # A native PR row pins the head or merge, but does not pin the PR base or
            # prove that the new-scope read for that row succeeded. Recheck updated
            # PRs, even at an unchanged head; a retargeted PR can have a new diff.
            elif dest not in results or "unresolved" in results[dest]:
                work.append((key,r))
        check_files(api, work, results)
        def inspect(repo, sha):
            key = (repo, sha)
            if key not in commit_paths or "unresolved" in commit_paths[key]:
                try:
                    commit_paths[key] = {"paths":tree_targets(api, *key, tree_cache)}
                except (Incomplete, KeyError, TypeError, ValueError) as exc:
                    commit_paths[key] = {"unresolved":str(exc)}
            return commit_paths[key]

        main_paths = inspect(UPSTREAM, main).get("paths") if main else None
        canonical_changed = main_paths is not None and main_paths != initial["canonical_entries"]
        # An unchanged fork can newly diverge if a canonical path is removed or edited.
        for sha in sorted({sha for name,sha in refs.items()
                           if canonical_changed or old_refs.get(name) != sha}):
            inspect(FORK, sha)
        after = snapshot(api)
        history.append({"pass":pass_no,"opened_or_updated":len(prs),"new_pr_diffs":len(work),
                        "fork_refs":len(refs),"read_errors":read_errors, "checked_at":now()})
        if not read_errors and not after[3] and shape(before) == shape(after):
            stable = True
            break
        if after[3]:
            # Retain both enumerations when the final one failed mid-page.
            carry = dict(prs)
            carry.update(after[0])
            carry_refs = dict(refs)
            carry_refs.update(after[1])
            after = (carry,carry_refs,after[2] or main,after[3])
        before = after
    live_prs, refs, main, errors = before
    report = {"started":started,"finished":now(),"since_inclusive":SINCE,
              "merge_cutoff":initial["native_merge_cutoff"], "native_sha256":NATIVE_SHA,
              "targets":list(TARGETS),"stable_at_readback":stable,"passes":history,
              "claim_clearance":False,"requests":api.used,"enumeration_errors":errors,
              "canonical_main":main,"canonical":commit_paths.get((UPSTREAM,main),
                                      {"unresolved":"canonical was not inspected"}),
              "pull_requests":[], "fork_heads":refs, "fork_deltas":{},
              "removed_fork_refs":sorted(set(old_refs)-set(refs)) if not errors else None}
    for (repo,n),r in sorted(live_prs.items()):
        result = results.get(((repo,n),revision(r)),{"unresolved":"new revision at final read"})
        report["pull_requests"].append({"repo":repo,"number":n,"state":r["state"],
            "head":r["headRefOid"],"base":r["baseRefOid"],"base_ref":r["baseRefName"],
            "version":revision(r)[4] or r["headRefOid"],"updated_at":r["updatedAt"],
            "same_native_version":(repo,n,r["state"],revision(r)[4] or r["headRefOid"]) in native,
            **result})
    canonical_paths = report["canonical"].get("paths")
    canonical_changed = canonical_paths is not None and canonical_paths != initial["canonical_entries"]
    report["canonical_target_entries_changed"] = None if canonical_paths is None else canonical_changed
    for name,sha in sorted(refs.items()):
        if canonical_changed or old_refs.get(name) != sha:
            report["fork_deltas"][name] = {"old":old_refs.get(name),"head":sha,
                **commit_paths.get((FORK,sha),{"unresolved":"fork revision was not inspected"})}
    for item in report["fork_deltas"].values():
        if canonical_paths is not None and "paths" in item:
            item["differences_from_current_main"] = {
                p: {"fork":v,"canonical":canonical_paths.get(p)} for p,v in item["paths"].items()
                if canonical_paths.get(p) != v}
    observations = [report["canonical"],*report["fork_deltas"].values(),*report["pull_requests"]]
    report["tail_complete"] = stable and not errors and all("unresolved" not in r for r in observations)
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-zip",required=True,type=Path)
    p.add_argument("--initial-summary",required=True,type=Path)
    p.add_argument("--summary-sha256",required=True)
    p.add_argument("--output",required=True,type=Path)
    p.add_argument("--eligibility-cache",type=Path)
    p.add_argument("--checked-source",type=Path,default=Path("checked"))
    p.add_argument("--max-requests",default=360,type=int)
    p.add_argument("--minutes",default=12,type=float)
    p.add_argument("--pace",default=.6,type=float)
    p.add_argument("--passes",default=3,type=int)
    args=p.parse_args()
    if min(args.max_requests,args.minutes,args.passes)<=0 or args.pace < 0:
        p.error("positive request, time and pass limits and nonnegative pace required")
    api = GitHub(os.getenv("GH_TOKEN") or os.getenv("GITHUB_TOKEN"),args.max_requests,
                 args.minutes*60,args.pace)
    try:
        summary, prs, refs = native_input(args.native_zip,args.initial_summary,args.summary_sha256)
        if args.eligibility_cache:
            api.certified=certified_cache(api,args.eligibility_cache,args.native_zip.parent/"scope.json",
                                          args.checked_source,summary)
        report = run(api,summary,prs,refs,args.passes)
    except (Incomplete,ValueError,OSError,KeyError,TypeError,http.client.HTTPException,sqlite3.Error) as exc:
        report={"tail_complete":False,"claim_clearance":False,"error":f"{type(exc).__name__}: {exc}",
                "requests":api.used,"finished":now()}
    finally:
        if getattr(api,"certified",None) is not None:
            api.certified.db.close()
    if getattr(api,"certified",None) is not None:
        report["immutable_trees"]={"cache_hits":api.certified.hits,"git_fetches_verified":api.certified.fetched}
    report["initial_summary_sha256"] = args.summary_sha256
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=args.output.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")
            f.flush()
            temp.replace(args.output)
        finally:
            temp.unlink(missing_ok=True)
    return 0 if report["tail_complete"] else 2


if __name__ == "__main__":
    sys.exit(main())
