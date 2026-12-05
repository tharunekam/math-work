"""Collect actual changed paths on live open [batch] PR versions, including both sides of renames."""
import argparse
from collections import Counter, deque
from contextlib import contextmanager
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
spec = importlib.util.spec_from_file_location("oma_publish", REPO / "tools/oma_publish.py")
oma = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oma)
PUBLISHER_BASE = "aa0f6ea3d250ce16dc6327e1571a3e53c5029d56"
ERRORS = (oma.Unavailable, ValueError, KeyError, TypeError, AttributeError, IndexError)
BATCH_TITLE = re.compile(r"^\s*\[batch\]", re.I)
SCHEMA = "w68-open-batch-changes-v1"


class Paused(Exception):
    pass


class Budget:
    def __init__(self, minutes):
        self.deadline = time.monotonic() + 60 * minutes
        self.next_quota = 0
        self.quota = {}
        self.paused = None

    def check(self):
        now = time.monotonic()
        if self.paused:
            raise Paused(self.paused)
        if now >= self.deadline:
            raise Paused("time budget reached")
        if now < self.next_quota:
            return
        self.next_quota = now + 45
        rates = oma.gh_json("rate_limit")["resources"]
        self.quota = {key: {f: rates[key][f] for f in ("remaining", "reset")}
                      for key in ("graphql", "core")}
        if any(row["remaining"] <= 35 for row in self.quota.values()):
            self.paused = "reserved rate budget reached"
            raise Paused(self.paused)

    def failure(self, exc):
        if re.search(r"HTTP (403|429)|rate limit|abuse detection", str(exc), re.I):
            self.paused = "GitHub requested backoff"
            raise Paused(self.paused) from (exc if isinstance(exc, Exception) else None)


def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def version(pr):
    base, head = pr["baseRefOid"], pr["headRefOid"]
    if not (oma.GIT_SHA.fullmatch(base or "") and oma.GIT_SHA.fullmatch(head or "")):
        raise ValueError("invalid GitHub PR revision")
    return pr["number"], base, head


@contextmanager
def output_stream(path):
    with path.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as out:
        yield lambda row: out.write((packed(row) + "\n").encode())


def inventory(budget):
    started, rows, receipts = stamp(), {}, []
    upper = int(time.time())
    day = 86400
    start = max(1, (upper // day - 13) * day)
    windows = [(0, start - 1)] + [(lo, min(upper, lo + day - 1)) for lo in range(start, upper + 1, day)]
    paused = None
    for lo, hi in windows:
        observed = {}
        def observe(pr):
            version(pr)
            observed[pr["number"]] = pr
            budget.check()
        info = {"from": lo, "through": hi, "complete": False}
        try:
            budget.check()
            result = oma.open_competing_batches(updated_since="1970-01-01T00:00:00Z", observe=observe,
                                                created_window=(lo, hi))
            if observed != result or rows.keys() & result.keys():
                raise ValueError("observed inventory disagrees with the disjoint listing windows")
            info["complete"] = True
        except ERRORS + (Paused,) as exc:
            info["error"] = str(exc)[:260]
            if isinstance(exc, Paused):
                paused = str(exc)
            else:
                try:
                    budget.failure(exc)
                except Paused as stop:
                    paused = str(stop)
        rows.update(observed)
        info["observed"] = len(observed)
        receipts.append(info)
        if paused:
            break
    info = {"started": started, "cutoff_epoch": upper, "finished": stamp(), "observed": len(rows),
            "complete": len(receipts) == len(windows) and all(r["complete"] for r in receipts),
            "windows": receipts, "pause": paused}
    return rows, info


class Cache:
    def __init__(self, path):
        self.db = sqlite3.connect(path)
        self.db.execute("""CREATE TABLE IF NOT EXISTS files_v1(
            pr INTEGER, base TEXT, head TEXT, changed INTEGER, paths TEXT, checked TEXT,
            PRIMARY KEY(pr,base,head))""")

    def get(self, pr):
        return self.db.execute("SELECT changed,paths,checked FROM files_v1 WHERE pr=? AND base=? AND head=?",
                               version(pr)).fetchone()

    def put(self, pr, paths):
        values = sorted(paths)
        if not all(isinstance(path, str) and path and "\0" not in path for path in values):
            raise ValueError("invalid changed path")
        existing = self.get(pr)
        serialized = packed(values)
        if existing and existing[:2] != (pr["changedFiles"], serialized):
            raise ValueError("incompatible file lists for immutable PR revision")
        with self.db:
            self.db.execute("INSERT OR IGNORE INTO files_v1 VALUES (?,?,?,?,?,?)",
                            (*version(pr), pr["changedFiles"], serialized, stamp()))


class ApiFailure(oma.Unavailable):
    pass


def api_json(args, payload=None, timeout=45):
    command = ["gh", "api", *args]
    result = subprocess.run(command, input=packed(payload).encode() if payload else None,
                            capture_output=True, timeout=timeout)
    try:
        response = json.loads(result.stdout or b"null")
    except ValueError:
        response = None
    if result.returncode:
        errors = response.get("errors", []) if isinstance(response,dict) else []
        if not (isinstance(response,dict) and isinstance(response.get("data"),dict)):
            detail = "; ".join(str(e.get("message",""))[:190] for e in errors[:2] if isinstance(e, dict))
            if not detail and isinstance(response,dict):
                detail = str(response.get("message",""))[:190]
            detail = detail or result.stderr.decode("utf-8","replace").replace("\n"," ")[:210]
            raise ApiFailure(f"GitHub returned {detail or result.returncode}")
    if response is None:
        raise ApiFailure("GitHub returned an unreadable response")
    return response


META = oma.BATCH_FIELDS.replace(" changedFiles", "")
SHORT_PAGE = "files(first:20) { pageInfo { hasNextPage endCursor } nodes { path changeType } }"


def light_group(group, include_files=True):
    nodes = []
    for i, pr in enumerate(group):
        field = SHORT_PAGE if include_files else ""
        nodes.append('p%d: node(id:%s) { ... on PullRequest { %s %s } }' %
                     (i, json.dumps(pr["id"]), META, field))
    response = api_json(["graphql","--input","-"], {"query": "query { " + " ".join(nodes) + " }"})
    data = response.get("data")
    if not isinstance(data,dict):
        raise ApiFailure(str(response.get("errors",["missing GraphQL data"]))[:250])
    errors = {e["path"][0]: str(e.get("message",""))[:180] for e in response.get("errors",[])
              if isinstance(e,dict) and e.get("path")}
    return data,errors


def stable(pr, row, count):
    if type(count) is not int or count < 0 or not row or not BATCH_TITLE.match(row["title"]):
        raise ValueError("PR is gone, retitled or lacks valid file data")
    expected = dict(pr,changedFiles=count)
    oma.same_open_batch(expected,dict(row,changedFiles=count))
    return expected


def projected_files(pr):
    # gh follows all Link headers, then projects the paginated REST response inside
    # its own process. GitHub caps this endpoint at 3,000 changed files.
    query = "map(map({filename,status,previous_filename}))"
    pages = api_json(["--paginate","--slurp", "--jq",query,"--method","GET",
                      f"repos/{oma.UPSTREAM}/pulls/{pr['number']}/files","-F","per_page=100"],timeout=75)
    if not isinstance(pages,list) or any(not isinstance(page,list) for page in pages):
        raise ValueError("invalid GitHub changed-file pagination")
    files={}
    for page in pages:
        for entry in page:
            path=entry["filename"]
            if not isinstance(path,str) or not path or path in files:
                raise ValueError("invalid or repeated changed path")
            if entry["status"]=="renamed" and not entry.get("previous_filename"):
                raise ValueError("rename lacks previous filename")
            files[path]=entry
    if len(files)>=3000:
        # A list of exactly 3,000 may be a truncated larger PR. The count is
        # requested individually only in this exceptional case.
        route=f"repos/{oma.UPSTREAM}/pulls/{pr['number']}"
        meta=api_json(["--jq","{head:.head.sha,base:.base.sha,changed_files}",route])
        if (meta["base"],meta["head"],meta["changed_files"])!=(pr["baseRefOid"],pr["headRefOid"],len(files)):
            raise ValueError("REST changed-file list reached GitHub's truncation limit")
    paths=set(files)
    paths.update(e["previous_filename"] for e in files.values() if e["status"]=="renamed")
    return len(files), paths


def small_files(pr, row):
    stable(pr,row,0)
    files=row["files"]
    nodes=files["nodes"]
    next_page=files["pageInfo"]["hasNextPage"]
    if type(next_page) is not bool or not isinstance(nodes,list) or len(nodes)>20:
        raise ValueError("invalid GraphQL file connection")
    if next_page or any(f["changeType"]=="RENAMED" for f in nodes):
        return None
    paths={f["path"] for f in nodes}
    if len(nodes)!=len(paths):
        raise ValueError("duplicate changed paths")
    # A terminal connection explicitly has no further page. Unlike changedFiles,
    # this does not require GitHub to calculate the same diff a second time.
    return stable(pr,row,len(paths)),paths


def hydrate(rows, cache, budget):
    items=[pr for _,pr in sorted(rows.items()) if cache.get(pr) is None]
    groups=deque(items[i:i+4] for i in range(0,len(items),4))
    errors={}
    trouble=Counter()
    annotated=0
    graphql_retry_at=0
    while groups:
        budget.check()
        group=groups.popleft()
        fallbacks=[]
        try:
            if time.monotonic()<graphql_retry_at:
                nodes,node_errors={},{}
            else:
                nodes,node_errors=light_group(group)
        except ERRORS + (subprocess.TimeoutExpired,) as exc:
            budget.failure(exc)
            trouble[str(exc)[:220]]+=1
            if annotated<4:
                print(f"File query for {len(group)} PRs failed: {str(exc)[:220]}",flush=True)
                annotated+=1
            if len(group)<=2 or sum(trouble.values())>=2:
                graphql_retry_at=time.monotonic()+300
            if len(group)>1 and time.monotonic()>=graphql_retry_at:
                mid=len(group)//2
                groups.appendleft(group[mid:])
                groups.appendleft(group[:mid])
                continue
            nodes,node_errors={},{}
        for i,pr in enumerate(group):
            alias=f"p{i}"
            try:
                if alias in node_errors:
                    raise ApiFailure(node_errors[alias])
                row=nodes.get(alias)
                if row is None or row.get("files") is None:
                    fallbacks.append(pr)
                    continue
                verified=small_files(pr,row)
                if verified is None:
                    fallbacks.append(pr)
                else:
                    cache.put(*verified)
            except ERRORS as exc:
                budget.failure(exc)
                errors[pr["number"]]=str(exc)[:250]
                # A partial or stale GraphQL reply cannot establish the file set.
                # The independent REST listing still may, with a fresh identity check.
                fallbacks.append(pr)
        pending={}
        for pr in fallbacks:
            budget.check()
            try:
                pending[pr["number"]]=projected_files(pr)
            except ERRORS + (subprocess.TimeoutExpired,) as exc:
                budget.failure(exc)
                errors[pr["number"]]=str(exc)[:250]
        if pending:
            group2=[pr for pr in fallbacks if pr["number"] in pending]
            try:
                confirmed,node_errors=light_group(group2,include_files=False)
            except ERRORS + (subprocess.TimeoutExpired,) as exc:
                budget.failure(exc)
                confirmed,node_errors={},{}
                for pr in group2: errors[pr["number"]]=str(exc)[:250]
            for i,pr in enumerate(group2):
                try:
                    alias=f"p{i}"
                    if alias in node_errors:
                        raise ApiFailure(node_errors[alias])
                    count,paths=pending[pr["number"]]
                    cache.put(stable(pr,confirmed[alias],count),paths)
                    errors.pop(pr["number"],None)
                except ERRORS as exc:
                    budget.failure(exc)
                    errors[pr["number"]]=str(exc)[:250]
        if len(groups)%50==0:
            print(f"remaining request groups: {len(groups)}; file-query errors: {dict(trouble.most_common(2))}",flush=True)
    return errors


def watch_function(config):
    exact = set(config["exact_paths"])
    ids = "|".join(re.escape(i) for i in config["target_roots"])
    root_file = re.compile(r"(proofs|statements)/(" + ids + r")\.lean")
    reduction = re.compile(r"reductions/(" + ids + r")\.R[1-9][0-9]*\.lean")
    def watch(path):
        keys = [path] if path in exact else []
        match = root_file.fullmatch(path)
        if match:
            keys.append(match[2])
        else:
            match = reduction.fullmatch(path)
            if match:
                keys.append(match[1])
        return keys
    return watch


def emit(out, cache, inventories, errors, budget, pause):
    config = json.loads((HERE / "watch.json").read_text())
    watch = watch_function(config)
    keys = config["exact_paths"] + config["target_roots"]
    (phase, rows, last) = inventories[-1]
    covered = 0
    counts = Counter()
    hashes = {}
    with output_stream(out / "verified-versions.jsonl.gz") as write:
        for n, base, head, changed, values, checked in cache.db.execute(
                "SELECT pr,base,head,changed,paths,checked FROM files_v1 ORDER BY pr,base,head"):
            write({"pr": n, "base": base, "head": head, "changed_files": changed,
                   "paths": json.loads(values), "checked": checked})
    for label, inv, _ in inventories:
        with output_stream(out / (label + "-watched.jsonl.gz")) as hit:
            for n, pr in sorted(inv.items()):
                rec = cache.get(pr)
                if rec:
                    for path in json.loads(rec[1]):
                        for target in watch(path):
                            hit({"pr": n, "base": pr["baseRefOid"], "head": pr["headRefOid"],
                                 "path": path, "target": target, "updated": pr["updatedAt"]})
        with output_stream(out / (label + "-inventory.jsonl.gz")) as write:
            for n in sorted(inv):
                write(inv[n])
    with output_stream(out / "pr-paths.jsonl.gz") as write, \
         output_stream(out / "watched-paths.jsonl.gz") as hit, \
         output_stream(out / "unresolved.jsonl.gz") as gap:
        for number, pr in sorted(rows.items()):
            n, base, head = version(pr)
            key = {"pr": n, "base": base, "head": head, "updated": pr["updatedAt"]}
            rec = cache.get(pr)
            if rec is None:
                gap({**key, "reason": errors.get(n, "changed paths not verified for this revision")})
                continue
            covered += 1
            changed, paths, when = rec
            values = json.loads(paths)
            write({**key, "author": (pr.get("author") or {}).get("login"), "changed_files": changed,
                   "paths": values, "checked": when})
            for path in values:
                for target in watch(path):
                    hit({**key, "target": target, "path": path})
                    counts[target] += 1
    for path in sorted(out.glob("*.jsonl.gz")):
        with path.open("rb") as f:
            hashes[path.name] = hashlib.file_digest(f, "sha256").hexdigest()
    complete = last["complete"] and covered == len(rows) and phase == "terminal"
    report = {"schema": SCHEMA, "status": "COMPLETE_FOR_LISTED_VERSIONS" if complete else "PARTIAL",
              "repository": oma.UPSTREAM, "base_branch": "main", "prefix": "[batch]",
              "publisher_base": PUBLISHER_BASE, "source": os.environ.get("GITHUB_SHA"),
              "run": os.environ.get("GITHUB_RUN_ID"), "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "inventories": {name: info for name, _, info in inventories},
              "reported_inventory": phase, "listed": len(rows), "verified": covered,
              "total_cached_versions": cache.db.execute("SELECT COUNT(*) FROM files_v1").fetchone()[0],
              "unresolved": len(rows) - covered, "pause": pause, "last_quota": getattr(budget,"quota",{}),
              "watched_path_observations": {k: counts[k] for k in keys}, "checksums": hashes,
              "claim_clearance": False, "finished": stamp(),
              "interpretation": "Paths touched by the observed PR version include both names of a rename. A match alone does not establish an addition, acceptance or canonical landing. Refresh membership and versions again before publishing or claiming; partial output cannot establish absence."}
    (out / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, sort_keys=True), flush=True)


def restore_inventory(directory):
    if directory is None:
        return None
    info=json.loads((directory/"summary.json").read_text())
    assert info["schema"]==SCHEMA and info["repository"]==oma.UPSTREAM and info["source"]=="ca38dc08c57707ff8c4d8a8b7ac1d1edbfb7057e"
    assert str(info["run"])=="47493049940" and str(info["attempt"])=="1"
    receipt=info["inventories"]["initial"]
    if receipt["complete"] is not True:
        raise ValueError("the saved membership is partial")
    path=directory/"initial-inventory.jsonl.gz"
    with path.open("rb") as f:
        digest=hashlib.file_digest(f,"sha256").hexdigest()
    if digest!=info["checksums"][path.name] or digest!="623643df6d17ebb26c89c9833ee0d151954cf4be5111a14625044a60292c25f7":
        raise ValueError("saved membership checksum changed")
    rows={}
    with gzip.open(path,"rt") as f:
        for line in f:
            pr=json.loads(line)
            n,base,head=version(pr)
            if n in rows or pr["state"]!="OPEN" or pr["baseRefName"]!="main" or not BATCH_TITLE.match(pr["title"]):
                raise ValueError("invalid saved open batch")
            rows[n]=pr
    if len(rows)!=receipt["observed"] or len(rows)!=6028:
        raise ValueError("saved membership incomplete")
    return rows,{**receipt,"reused_from_run":47493049940}


def run(out, minutes, prior=None):
    out.mkdir(parents=True, exist_ok=True)
    cache = Cache(out / "cache.sqlite")
    budget = Budget(minutes)
    inventories, errors, pause = [], {}, None
    try:
        for label in ("initial", "terminal"):
            saved = restore_inventory(prior) if label == "initial" else None
            rows, info = saved if saved is not None else inventory(budget)
            inventories.append((label, rows, info))
            print(f"{label} inventory: {info}", flush=True)
            if info["pause"]:
                raise Paused(info["pause"])
            errors.update(hydrate(rows, cache, budget))
    except (Paused,) + ERRORS as exc:
        pause = str(exc)[:260]
    finally:
        if inventories:
            emit(out, cache, inventories, errors, budget, pause)
        cache.db.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("open-batch-result"))
    parser.add_argument("--minutes", type=int, choices=range(1, 81), default=65)
    parser.add_argument("--prior", type=Path)
    args = parser.parse_args()
    run(args.out, args.minutes, args.prior)
