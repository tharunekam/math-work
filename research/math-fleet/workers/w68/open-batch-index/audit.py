"""Collect actual changed paths on live open [batch] PR versions, including both sides of renames."""
import argparse
import concurrent.futures
import tempfile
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

        self.db.execute("CREATE TABLE IF NOT EXISTS receipts_v1(pr INTEGER,base TEXT,head TEXT,method TEXT,merge_base TEXT,commits INTEGER, PRIMARY KEY(pr,base,head))")

    def get(self, pr):
        return self.db.execute("SELECT changed,paths,checked FROM files_v1 WHERE pr=? AND base=? AND head=?",
                               version(pr)).fetchone()

    def put(self, pr, paths, method="github-files", merge_base=None, commits=None):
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
            self.db.execute("INSERT OR IGNORE INTO receipts_v1 VALUES(?,?,?,?,?,?)",
                            (*version(pr),method,merge_base,commits))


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


def commit_counts(group):
    fields = META + " commits { totalCount }"
    nodes = ['p%d: node(id:%s) { ... on PullRequest { %s } }' %
             (i,json.dumps(pr["id"]),fields) for i,pr in enumerate(group)]
    result = api_json(["graphql","--input","-"], {"query":"query { "+" ".join(nodes)+" }"})
    data=result.get("data") or {}
    counts={}
    for i,pr in enumerate(group):
        row=data.get(f"p{i}")
        if not row:
            continue
        try:
            stable(pr,row,0)
            n=row["commits"]["totalCount"]
            if type(n) is int and n>0:
                counts[pr["number"]]=(n,None)
        except ERRORS:
            continue
    return counts


def rest_count(pr):
    query = "{id:.node_id,number,title,state,updated:.updated_at,base:.base.sha,head:.head.sha,base_ref:.base.ref,repo:.base.repo.full_name,commits,changed_files}"
    v=api_json(["--jq",query,f"repos/{oma.UPSTREAM}/pulls/{pr['number']}"],timeout=20)
    identity=(v["id"],v["number"],v["state"],v["base_ref"],v["repo"].lower(),v["base"],v["head"],v["updated"])
    if identity!=(pr["id"],pr["number"],"open","main",oma.UPSTREAM,pr["baseRefOid"],pr["headRefOid"],pr["updatedAt"]):
        raise ValueError("REST metadata no longer matches the listed open version")
    if not BATCH_TITLE.match(v["title"]) or type(v["commits"]) is not int or v["commits"]<1:
        raise ValueError("invalid REST count or changed batch title")
    return v["commits"],v["changed_files"]


def git(repo,args,*,data=None,seconds=60,check=True):
    cmd=["git","-C",str(repo),*args]
    p=subprocess.run(cmd,input=data,capture_output=True,timeout=seconds,env={**os.environ,"GIT_NO_LAZY_FETCH":"1",
                     "GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1"})
    if check and p.returncode:
        raise ValueError("git "+args[0]+": "+p.stderr.decode("utf-8","replace")[-200:])
    return p.stdout


def linear_paths(repo, pr, count):
    # GitHub counts commits reachable from head but not base. Along a chain of N
    # single-parent commits and exactly N commits ahead, the next parent is the
    # merge base. Multi-parent histories without a directly reached base stay unresolved.
    head=pr["headRefOid"]
    current=head
    for _ in range(count):
        raw=git(repo,["cat-file","commit",current])
        parents=[line[7:].decode() for line in raw.split(b"\n\n",1)[0].split(b"\n") if line.startswith(b"parent ")]
        if len(parents)!=1 or not oma.GIT_SHA.fullmatch(parents[0]):
            return None
        current=parents[0]
    return changed_paths(repo,current,head)


def changed_paths(repo,merge_base,head):
    diff=git(repo,["diff-tree","-r","--no-renames","--no-ext-diff","--no-commit-id",
                   "--name-status","-z",merge_base,head,"--"])
    parts=diff.split(b"\0")
    if parts[-1]!=b"" or len(parts)%2!=1:
        raise ValueError("malformed Git changed-file listing")
    names={}
    for mode,raw in zip(parts[0:-1:2],parts[1:-1:2]):
        name=raw.decode("utf-8","surrogateescape")
        if mode not in (b"A",b"D",b"M",b"T") or not name or name in names:
            raise ValueError("invalid Git changed file")
        names[name]=mode
    # Git without rename detection intentionally returns both names. If adds and
    # deletes coexist, only the GitHub rename-aware changed_files count may differ.
    unambiguous=not (b"A" in names.values() and b"D" in names.values())
    return merge_base, set(names), len(names) if unambiguous else None


def audit_native(group, counts, cache, budget, errors):
    buckets={}
    for pr in group:
        n=counts.get(pr["number"],(0,None))[0]
        if 1<=n<=32:
            bucket=1<<(n-1).bit_length()
            buckets.setdefault(bucket,[]).append(pr)
    for depth,prs in sorted(buckets.items()):
        budget.check()
        with tempfile.TemporaryDirectory() as tmp:
            repo=Path(tmp)
            git(repo,["init","-q","--bare"])
            git(repo,["remote","add","origin",f"https://github.com/{oma.UPSTREAM}.git"])
            git(repo,["config","remote.origin.promisor","true"])
            git(repo,["config","remote.origin.partialclonefilter","blob:none"])
            git(repo,["-c","protocol.version=2","-c","fetch.negotiationAlgorithm=noop","fetch","-q",
                      "--no-tags","--no-write-fetch-head","--no-auto-maintenance","--recurse-submodules=no",
                      "--filter=blob:none",f"--depth={depth+1}","--stdin","origin"],
                data=("".join(p["headRefOid"]+"\n" for p in prs)).encode(),seconds=150,check=False)
            for pr in prs:
                number=pr["number"]
                count,official=counts[number]
                try:
                    evidence=linear_paths(repo,pr,count)
                    if evidence is None:
                        errors[number]="nonlinear Git history requires actual GitHub changed-file pagination"
                        continue
                    base,paths,derived=evidence
                    if official is not None and (official>len(paths) or (derived is not None and derived!=official)):
                        raise ValueError("native changed-file count disagrees with GitHub")
                    checked=dict(pr,changedFiles=official if official is not None else derived)
                    cache.put(checked,paths,method="git-linear",merge_base=base,commits=count)
                    errors.pop(number,None)
                except (ValueError,subprocess.TimeoutExpired) as exc:
                    errors[number]=str(exc)[:250]


def certified_merge_base(repo, pr, ahead):
    """Certify a comparison from pinned commits and the upstream PR ahead count, even in shallow history."""
    head,base=pr["headRefOid"],pr["baseRefOid"]
    def ancestor(a,b):
        result=subprocess.run(["git","-C",str(repo),"merge-base","--is-ancestor",a,b],
                              env={**os.environ,"GIT_NO_LAZY_FETCH":"1"},capture_output=True,timeout=20)
        return result.returncode==0
    if ancestor(base,head):
        return base
    if ahead is not None and (type(ahead) is not int or not 1<=ahead<=2048):
        return None

    def difference(tip,candidate,limit):
        unique=set(git(repo,["rev-list",f"--max-count={limit+1}",tip,"^"+candidate]).decode().split())
        if len(unique)>limit:
            return None
        # A shallow boundary may suppress parent edges from rev-list. Inspect
        # the actual commit headers and require every outgoing edge to lead
        # into the proved common history.
        frontier=set()
        for oid in unique:
            header=git(repo,["cat-file","commit",oid]).split(b"\n\n",1)[0]
            frontier.update(line[7:].decode() for line in header.splitlines() if line.startswith(b"parent "))
        if any(not ancestor(parent,candidate) for parent in frontier-unique):
            return None
        return unique

    merge_bases=git(repo,["merge-base","--all",base,head],check=False).decode().split()
    for candidate in merge_bases:
        if not ancestor(candidate,base):
            continue
        head_only=difference(head,candidate,ahead if ahead is not None else 512)
        if head_only is None:
            continue
        if ahead is not None:
            if len(head_only)==ahead:
                return candidate
            continue
        # Without a provider count, close both sides of the comparison. If
        # there is no shared commit outside candidate's history, candidate is
        # the unique best common ancestor in the full source graph.
        base_only=difference(base,candidate,512)
        if base_only is not None and head_only.isdisjoint(base_only):
            return candidate
    return None


def nonlinear_stage(group,counts,cache,budget,errors):
    residual=[p for p in group if cache.get(p) is None]
    if not residual:
        return
    with tempfile.TemporaryDirectory() as tmp:
        repo=Path(tmp)
        git(repo,["init","-q","--bare"])
        git(repo,["remote","add","origin",f"https://github.com/{oma.UPSTREAM}.git"])
        git(repo,["config","remote.origin.promisor","true"])
        git(repo,["config","remote.origin.partialclonefilter","tree:0"])
        found={}
        for depth in (16,96,384):
            budget.check()
            todo=[p for p in residual if p["number"] not in found]
            if not todo:break
            refs=sorted({p[k] for p in todo for k in ("baseRefOid","headRefOid")})
            git(repo,["-c","protocol.version=2","fetch","-q","--no-tags","--no-write-fetch-head",
                      "--no-auto-maintenance","--filter=tree:0",f"--depth={depth}","--stdin","origin"],
                data=("\n".join(refs)+"\n").encode(),seconds=120,check=False)
            for p in todo:
                n=p["number"]
                try:
                    mb=certified_merge_base(repo,p,counts.get(n,(None,None))[0])
                    if mb:found[n]=mb
                except (ValueError,subprocess.TimeoutExpired) as exc:
                    errors[n]=str(exc)[:240]
        if not found:return
        trees=set()
        for p in residual:
            if p["number"] in found:
                for oid in (found[p["number"]],p["headRefOid"]):
                    header=git(repo,["cat-file","commit",oid]).split(b"\n",1)[0]
                    if not header.startswith(b"tree ") or not oma.GIT_SHA.fullmatch(header[5:].decode()):
                        raise ValueError("commit has no valid root tree")
                    trees.add(header[5:].decode())
        git(repo,["-c","protocol.version=2","fetch","-q","--no-tags","--no-write-fetch-head","--no-auto-maintenance",
                  "--filter=blob:none","--stdin","origin"],data=("\n".join(sorted(trees))+"\n").encode(),
            seconds=125,check=False)
        for p in residual:
            n=p["number"]
            if n not in found:continue
            try:
                mb,paths,derived=changed_paths(repo,found[n],p["headRefOid"])
                count,official=counts.get(n,(None,None))
                if official is not None and (official>len(paths) or (derived is not None and derived!=official)):
                    raise ValueError("certified merge-base diff disagrees with GitHub changed-file count")
                cache.put(dict(p,changedFiles=official if official is not None else derived),paths,
                          method="git-merge-base",merge_base=mb,commits=count)
                errors.pop(n,None)
            except (ValueError,subprocess.TimeoutExpired) as exc:
                errors[n]=str(exc)[:240]

def full_merge_pair(repo, base, head):
    """Require closed, non-shallow commit ancestry and a unique merge base."""
    if git(repo, ["rev-parse", "--is-shallow-repository"]).strip() != b"false":
        raise ValueError("a complete-DAG certificate cannot use a shallow repository")
    git(repo, ["rev-list", "--count", base, head], seconds=45)
    bases = git(repo, ["merge-base", "--all", base, head]).decode().split()
    if len(bases) != 1 or not oma.GIT_SHA.fullmatch(bases[0]):
        raise ValueError("no unique merge base in complete history")
    ahead = int(git(repo, ["rev-list", "--count", head, "^" + base], seconds=45))
    return bases[0], ahead


def full_history_stage(rows, cache, budget, repo):
    errors = {}
    pending = [p for _, p in sorted(rows.items()) if cache.get(p) is None]
    if not pending:
        return errors
    if not (repo / "HEAD").exists():
        repo.mkdir(parents=True, exist_ok=True)
        git(repo, ["init", "-q", "--bare"])
        git(repo, ["remote", "add", "origin", f"https://github.com/{oma.UPSTREAM}.git"])
        git(repo, ["config", "remote.origin.promisor", "true"])
        git(repo, ["config", "remote.origin.partialclonefilter", "tree:0"])
    base_fetch = ["-c", "protocol.version=2", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                  "--no-auto-maintenance", "--recurse-submodules=no"]
    for start in range(0, len(pending), 24):
        budget.check()
        group = pending[start:start+24]
        refs = sorted({p[k] for p in group for k in ("headRefOid", "baseRefOid")})
        try:
            git(repo, [*base_fetch, "--filter=tree:0", "--stdin", "origin"],
                data=("\n".join(refs)+"\n").encode(), seconds=210)
            updates = "".join(f"update refs/observed/{oid} {oid}\n" for oid in refs).encode()
            git(repo, ["update-ref", "--stdin"], data=updates)
        except (ValueError, subprocess.TimeoutExpired) as exc:
            errors.update({p["number"]: str(exc)[:240] for p in group})
            continue
        pairs = []
        trees = set()
        for p in group:
            budget.check()
            n, base, head = version(p)
            try:
                mb, ahead = full_merge_pair(repo, base, head)
                pair_trees = []
                for oid in (mb, head):
                    line = git(repo, ["cat-file", "commit", oid]).split(b"\n", 1)[0]
                    if not line.startswith(b"tree ") or not oma.GIT_SHA.fullmatch(line[5:].decode()):
                        raise ValueError("invalid root tree")
                    pair_trees.append(line[5:].decode())
                trees.update(pair_trees)
                pairs.append((p, mb, ahead))
            except (ValueError, subprocess.TimeoutExpired) as exc:
                errors[n] = str(exc)[:240]
        if trees:
            try:
                git(repo, [*base_fetch, "--filter=blob:none", "--stdin", "origin"],
                    data=("\n".join(sorted(trees))+"\n").encode(), seconds=180)
            except (ValueError, subprocess.TimeoutExpired) as exc:
                errors.update({p["number"]: str(exc)[:240] for p, _, _ in pairs})
                continue
        for p, mb, ahead in pairs:
            try:
                _, paths, derived = changed_paths(repo, mb, p["headRefOid"])
                cache.put(dict(p, changedFiles=derived), paths, method="git-complete-dag",
                          merge_base=mb, commits=ahead)
                errors.pop(p["number"], None)
            except (ValueError, subprocess.TimeoutExpired) as exc:
                errors[p["number"]] = str(exc)[:240]
        print("complete DAG", start+len(group), "of", len(pending), "current slice verified",
              sum(cache.get(p) is not None for p in group), "of", len(group), flush=True)
    return errors


def native_stage(rows,cache,budget):
    errors={}
    pending=[p for _,p in sorted(rows.items()) if cache.get(p) is None]
    next_group_query=0
    for offset in range(0,len(pending),64):
        budget.check()
        group=pending[offset:offset+64]
        try:
            counts=commit_counts(group) if time.monotonic()>=next_group_query else {}
        except ERRORS + (subprocess.TimeoutExpired,) as exc:
            budget.failure(exc)
            print("GitHub commit-count query: "+str(exc)[:230],flush=True)
            next_group_query=time.monotonic()+300
            counts={}
        missing=[p for p in group if p["number"] not in counts]
        # Metadata is a separate, smaller endpoint than the failing file service.
        if missing:
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
                tasks={executor.submit(rest_count,pr):pr for pr in missing}
                for future in concurrent.futures.as_completed(tasks):
                    pr=tasks[future]
                    try: counts[pr["number"]]=future.result()
                    except ERRORS + (subprocess.TimeoutExpired,) as exc:
                        budget.failure(exc)
                        errors[pr["number"]]=str(exc)[:250]
        try:
            audit_native(group,counts,cache,budget,errors)
            nonlinear_stage(group,counts,cache,budget,errors)
        except (ValueError,subprocess.TimeoutExpired) as exc:
            for pr in group:
                if cache.get(pr) is None: errors[pr["number"]]=str(exc)[:250]
        print("native slice",offset+len(group),"of",len(pending),"verified",
              sum(cache.get(pr) is not None for pr in group),"of",len(group),flush=True)
    return errors


def projected_files(pr):
    # gh follows all Link headers, then projects the paginated REST response inside
    # its own process. GitHub caps this endpoint at 3,000 changed files.
    query = "map({filename,status,previous_filename})"
    pages=[]
    for page in range(1,31):
        route=f"repos/{oma.UPSTREAM}/pulls/{pr['number']}/files?per_page=100&page={page}"
        part=api_json(["--jq",query,route],timeout=25)
        if not isinstance(part,list) or len(part)>100:
            raise ValueError("invalid GitHub changed-file page")
        pages.append(part)
        if len(part)<100:
            break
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
    reduction = re.compile(r"reductions/(" + ids + r")\.R0*[1-9][0-9]*\.lean")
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
    with output_stream(out / "verification-methods.jsonl.gz") as write:
        for n,base,head,method,merge_base,commits in cache.db.execute(
                "SELECT pr,base,head,method,merge_base,commits FROM receipts_v1 ORDER BY pr,base,head"):
            write({"pr":n,"base":base,"head":head,"method":method,"merge_base":merge_base,"ahead_commits":commits})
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
    assert info["schema"]==SCHEMA and info["repository"]==oma.UPSTREAM and info["source"]=="503a9243e87f5ae60f9e1c77f7bd8a29577dd1dc"
    assert str(info["run"])=="47503080553" and str(info["attempt"])=="1"
    receipt=info["inventories"]["terminal"]
    if receipt["complete"] is not True:
        raise ValueError("the saved membership is partial")
    path=directory/"terminal-inventory.jsonl.gz"
    with path.open("rb") as f:
        digest=hashlib.file_digest(f,"sha256").hexdigest()
    if digest!=info["checksums"][path.name] or digest!="232ec4bac7a57d06cccef52301cab1965b221a27ecc223c1db1baf88a9df1b2a":
        raise ValueError("saved membership checksum changed")
    rows={}
    with gzip.open(path,"rt") as f:
        for line in f:
            pr=json.loads(line)
            n,base,head=version(pr)
            if n in rows or pr["state"]!="OPEN" or pr["baseRefName"]!="main" or not BATCH_TITLE.match(pr["title"]):
                raise ValueError("invalid saved open batch")
            rows[n]=pr
    if len(rows)!=receipt["observed"] or len(rows)!=6211:
        raise ValueError("saved membership incomplete")
    return rows,{**receipt,"reused_from_run":47503080553}


class InitialBudget:
    def __init__(self, budget):
        self.budget=budget
        remaining=budget.deadline-time.monotonic()
        self.deadline=budget.deadline-min(5*60,remaining/5)

    def check(self):
        self.budget.check()
        if time.monotonic()>=self.deadline:
            raise InitialFinished()

    def failure(self, exc):
        self.budget.failure(exc)


class InitialFinished(Exception):
    pass


def run(out, minutes, prior=None, probe=False):
    out.mkdir(parents=True, exist_ok=True)
    cache = Cache(out / "cache.sqlite")
    budget = Budget(minutes)
    inventories, errors, pause = [], {}, None
    try:
        for label in (("initial",) if probe else ("initial","terminal")):
            saved = restore_inventory(prior) if label == "initial" else None
            rows, info = saved if saved is not None else inventory(budget)
            if probe:
                ordered=sorted(rows)
                fixed=[n for n in (173219,184174,186582,196096) if n in rows]
                sample=fixed+[ordered[i*(len(ordered)-1)//19] for i in range(20)] if ordered else []
                rows={n:rows[n] for n in sorted(set(sample))}
                info={**info, "complete":False, "probe":True, "observed":len(rows)}
            inventories.append((label, rows, info))
            print(f"{label} inventory: {info}", flush=True)
            if info["pause"]:
                raise Paused(info["pause"])
            phase_budget=InitialBudget(budget) if label=="initial" and not probe else budget
            try:
                if os.environ.get("W68_COMPLETE_DAG") == "1":
                    errors.update(full_history_stage(rows, cache, phase_budget, out.parent / "pending-commit-graph.git"))
                errors.update(native_stage(rows,cache,phase_budget))
                errors.update(hydrate(rows,cache,phase_budget))
            except InitialFinished:
                print("Initial coverage checkpointed; refreshing terminal membership",flush=True)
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
    parser.add_argument("--probe", action="store_true")
    args = parser.parse_args()
    run(args.out, args.minutes, args.prior, args.probe)
