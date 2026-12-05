"""Read-only PR census. Git fetches commits and two levels of trees, never file contents."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess as sp
import tempfile
import time

import preflight as api

OUT = api.OUT
IDS = api.TARGETS
FILENAMES = [target + ".lean" for target in IDS]
CHECKED_NAMES = FILENAMES + ["oeis-a141849.lean"]
NATIVE_ENV = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")
DEADLINE = time.monotonic() + int(os.getenv("PREFLIGHT_SECONDS", "12600"))
REPORT = api.receipt
REPORT.update(method="git-tree-membership-v2", groups=0, inspected=0, matches=[])


def budget():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError("Run time budget reached. Immutable object results are in cache.sqlite.")


def git(repo, *args, data=None, limit=180, check=True):
    budget()
    return sp.run(["git", "-C", str(repo), *args], input=data, capture_output=True,
                  env=NATIVE_ENV, timeout=limit, check=check)


def write_report():
    REPORT["last_progress"] = api.stamp()
    api.save()


def read_entries(repo, tree, names):
    result = git(repo, "ls-tree", "-z", tree, "--", *names)
    found = {}
    for line in result.stdout.split(b"\x00"):
        if not line:
            continue
        header, rawname = line.split(b"\t", 1)
        _, kind, oid = header.decode().split(" ")
        name = rawname.decode()
        if name not in names or name in found:
            raise ValueError("Invalid ls-tree response")
        found[name] = (kind, api.require_oid(oid))
    return found


def remaining(repo, oids, kind):
    if not oids:
        return []
    text = git(repo, "cat-file", "--batch-check", data=("\n".join(oids)+"\n").encode()).stdout
    lines = text.decode().splitlines()
    if len(lines) != len(oids):
        raise ValueError("Incomplete object inventory")
    absent = []
    for expected, line in zip(oids, lines):
        fields = line.split()
        if fields[0] != expected or fields[1] not in (kind, "missing"):
            raise ValueError(f"Unexpected Git object: {line}")
        if fields[1] == "missing":
            absent.append(expected)
    return absent


def fetch(repo, oids, kind):
    wanted = remaining(repo, list(dict.fromkeys(oids)), kind)
    if not wanted:
        return
    details = ""
    for attempt in range(3):
        flags = ["--depth=1"] if kind == "commit" else []
        try:
            run = git(repo, "-c", "fetch.negotiationAlgorithm=noop", "-c", "gc.auto=0",
                      "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
                      "--recurse-submodules=no", "--filter=tree:0", *flags, "--stdin", "origin",
                      data=("\n".join(wanted)+"\n").encode(), limit=240, check=False)
            details = run.stderr.decode(errors="replace")[-400:]
        except sp.TimeoutExpired:
            details = "git fetch timed out"
        wanted = remaining(repo, wanted, kind)
        if not wanted:
            return
        time.sleep(2 ** (attempt + 1))
    if len(wanted) > 1:
        mid = len(wanted)//2
        fetch(repo, wanted[:mid], kind)
        fetch(repo, wanted[mid:], kind)
    else:
        raise RuntimeError(f"Could not fetch {kind} {wanted[0]}: {details}")


def open_cache(path):
    db = sqlite3.connect(path)
    with db:
        db.execute("CREATE TABLE IF NOT EXISTS metadata(version TEXT PRIMARY KEY)")
        version = json.dumps(["v2", CHECKED_NAMES])
        old = db.execute("SELECT version FROM metadata").fetchall()
        if old and old != [(version,)]:
            raise ValueError("Receipt cache version or target mismatch")
        db.execute("INSERT OR IGNORE INTO metadata VALUES (?)", (version,))
        db.execute("CREATE TABLE IF NOT EXISTS commits(oid TEXT PRIMARY KEY, root TEXT NOT NULL)")
        db.execute("CREATE TABLE IF NOT EXISTS roots(oid TEXT PRIMARY KEY, proofs TEXT)")
        db.execute("CREATE TABLE IF NOT EXISTS proofs(oid TEXT PRIMARY KEY, hits TEXT NOT NULL)")
    return db


def lookup(db, table, field, oids):
    found = {}
    for i in range(0,len(oids),400):
        group=oids[i:i+400]
        sql=f"SELECT oid,{field} FROM {table} WHERE oid IN ("+",".join("?" for _ in group)+")"
        found.update(db.execute(sql, group))
    return found


def tree_results(db, owner, commits):
    roots=lookup(db,"commits","root",commits)
    with tempfile.TemporaryDirectory(prefix="w68-objects-") as tmp:
        repo=Path(tmp)
        git(repo,"init","--bare","-q")
        git(repo,"remote","add","origin",f"https://github.com/{owner}/{api.REPO}.git")
        git(repo,"config","remote.origin.promisor","true")
        git(repo,"config","remote.origin.partialclonefilter","tree:0")
        missing=[c for c in commits if c not in roots]
        fetch(repo,missing,"commit")
        for commit in missing:
            raw=git(repo,"cat-file","commit",commit).stdout.split(b"\n",1)[0]
            if not raw.startswith(b"tree "): raise ValueError(f"Malformed commit {commit}")
            roots[commit]=api.require_oid(raw[5:].decode())
        with db:
            db.executemany("INSERT OR IGNORE INTO commits VALUES (?,?)",[(c,roots[c]) for c in missing])
        unique_roots=list(dict.fromkeys(roots[c] for c in commits))
        directory=lookup(db,"roots","proofs",unique_roots)
        missing=[r for r in unique_roots if r not in directory]
        fetch(repo,missing,"tree")
        for root in missing:
            item=read_entries(repo,root,["proofs"]).get("proofs")
            if item and item[0]!="tree":
                raise ValueError(f"Unexpected proofs directory type at {root}")
            directory[root]=item[1] if item else None
        with db:
            db.executemany("INSERT OR IGNORE INTO roots VALUES (?,?)",[(r,directory[r]) for r in missing])
        trees=list(dict.fromkeys(directory[r] for r in unique_roots if directory[r]))
        encoded=lookup(db,"proofs","hits",trees)
        missing=[t for t in trees if t not in encoded]
        # Nearby heads usually share almost all entries. Keep wanted objects in the same
        # pack for delta compression, release the complete temporary store after this group.
        for start in range(0,len(missing),128):
            chunk=missing[start:start+128]
            if shutil.disk_usage(tmp).free < (24 + 2 * len(chunk)) * 1024**2:
                raise OSError("Insufficient free space for the next proof-tree group")
            fetch(repo,chunk,"tree")
            for tree in chunk:
                rows=read_entries(repo,tree,CHECKED_NAMES)
                if any(kind!="blob" for kind,oid in rows.values()):
                    raise ValueError(f"Non-blob entry at target path in {tree}")
                encoded[tree]=json.dumps({name:oid for name,(_,oid) in rows.items()})
            with db:
                db.executemany("INSERT OR IGNORE INTO proofs VALUES (?,?)",[(t,encoded[t]) for t in chunk])
    out={}
    for commit in commits:
        tree=directory[roots[commit]]
        out[commit]=(tree,json.loads(encoded[tree]) if tree else {})
    return out


def inspect(db,owner,stream,rows):
    state=REPORT["scans"][stream]
    log=OUT/"git-observations.jsonl"
    for start in range(0,len(rows),256):
        group=rows[start:start+256]
        commits=list(dict.fromkeys(api.require_oid(sha) for name,sha in group))
        result=tree_results(db,owner,commits)
        with log.open("a") as fp:
            for label,sha in group:
                tree,hits=result[sha]
                fp.write(json.dumps([stream,label,sha,tree,hits],separators=(",",":"))+"\n")
                for name in FILENAMES:
                    if name in hits:
                        REPORT["matches"].append(dict(stream=stream,label=label,commit=sha,
                                                      path="proofs/"+name,blob=hits[name]))
                state["checked"]+=1
                if stream.endswith("/main-control") and "oeis-a141849.lean" not in hits:
                    raise ValueError("Missing independent known proof-path positive control")
        REPORT["groups"]+=1
        REPORT["inspected"]+=len(group)
        write_report()
        if REPORT["groups"]%10==0:
            print(stream,state["checked"],"/",len(rows),"group scans",REPORT["groups"],flush=True)
    state["complete"]=True
    write_report()


def begin(stream):
    state=REPORT["scans"][stream]={"listed":0,"checked":0,"complete":False,"listing_complete":False}
    return state


def branches(owner):
    url=f"https://github.com/{owner}/{api.REPO}.git"
    result=git(".","ls-remote","--heads",url,limit=120).stdout.decode()
    refs={}
    for line in result.splitlines():
        sha,name=line.split("\t")
        if name in refs: raise ValueError("Duplicate ref name")
        refs[name]=api.require_oid(sha)
    if "refs/heads/main" not in refs:raise ValueError("Missing canonical branch")
    return refs


def list_prs(owner,kind,cutoff,stream,state):
    merged=kind.startswith("merged")
    order="UPDATED_AT,direction:DESC" if cutoff else "CREATED_AT,direction:ASC"
    states="MERGED" if merged else "OPEN"
    fields="mergedAt mergeCommit{oid}" if merged else "headRefOid"
    body=("pullRequests(states:"+states+",first:100,after:$cursor,orderBy:{field:"+order+
          "}){nodes{number updatedAt "+fields+"} pageInfo{endCursor hasNextPage} totalCount}")
    cursor=None
    cursors=set()
    rows={}
    while True:
        budget()
        conn=api.query(owner,"$cursor:String",body,{"cursor":cursor})["pullRequests"]
        page=conn["pageInfo"]
        old=False
        for item in conn["nodes"]:
            if cutoff and item["updatedAt"]<cutoff:
                old=True
                break
            if merged and item["mergedAt"]<cutoff:continue
            sha=api.require_oid(item["mergeCommit"]["oid"] if merged else item["headRefOid"])
            rows[item["number"]]=sha
        state.update(listed=len(rows),pages=state.get("pages",0)+1,connection_total=conn["totalCount"])
        if old or not page["hasNextPage"]:break
        cursor=page["endCursor"]
        if not cursor or cursor in cursors or not conn["nodes"]:
            raise ValueError("Incomplete PR listing")
        cursors.add(cursor)
        if state["pages"]%10==0:write_report()
        if state["pages"]%50==0:print(stream,len(rows),"listed",flush=True)
    state["listing_complete"]=True
    write_report()
    return list(rows.items())


def run(db):
    def refs(owner,all_heads=False,ending=False):
        candidates=branches(owner)
        sets={"main-control":[("refs/heads/main",candidates["refs/heads/main"])]}
        if all_heads:sets["branches"]=list(candidates.items())
        for name,rows in sets.items():
            stream=owner+("/final/" if ending else "/initial/")+name
            state=begin(stream)
            state.update(listed=len(rows),listing_complete=True)
            inspect(db,owner,stream,rows)
    def pr(owner,kind,cutoff=None):
        stream=owner+"/"+kind
        state=begin(stream)
        rows=list_prs(owner,kind,cutoff,stream,state)
        with (OUT/"inventories.jsonl").open("a") as f:
            for label,sha in rows:
                f.write(json.dumps([stream,label,sha],separators=(",",":"))+"\n")
        inspect(db,owner,stream,rows)
    refs(api.UPSTREAM)
    refs(api.FORK,True)
    pr(api.FORK,"open")
    pr(api.UPSTREAM,"merged",api.CUTOFF)
    pr(api.UPSTREAM,"open")
    pr(api.UPSTREAM,"merged_delta",api.START)
    for owner in (api.FORK,api.UPSTREAM):pr(owner,"open_delta",api.START)
    refs(api.FORK,True,True)
    refs(api.UPSTREAM,ending=True)


if __name__=="__main__":
    try:
        write_report()
        with open_cache(OUT/"cache.sqlite") as db:
            run(db)
        REPORT["complete"]=True
    except Exception as exc:
        details=str(exc)
        if isinstance(exc,sp.CalledProcessError):details+=" "+exc.stderr.decode(errors="replace")[-600:]
        REPORT["error"]=type(exc).__name__+": "+details
        print(REPORT["error"],flush=True)
    finally:
        REPORT["finished"]=api.stamp()
        for name in ["cache.sqlite","git-observations.jsonl","inventories.jsonl"]:
            path=OUT/name
            if path.exists():
                with path.open("rb") as f:REPORT[name+"_sha256"]=hashlib.file_digest(f,"sha256").hexdigest()
        write_report()
    raise SystemExit(0 if REPORT["complete"] else 1)
