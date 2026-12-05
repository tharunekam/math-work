"""Read all authored upstream PR heads and compare every changed path to canonical Git."""
from datetime import datetime,timezone
from functools import lru_cache
import json
from pathlib import Path
import subprocess

def compare_open_prs(up, fk, remote_up, remote_fork, canonical_tree, forkheads, fork_trees, functions):
    git,entries,load_objects,commit_tree=functions
    fields="""number title url headRefOid headRefName baseRefName isDraft reviewDecision mergeable
            headRepository {nameWithOwner} changedFiles files(first:100){totalCount nodes{path}}
            reviewThreads(first:40){totalCount nodes{isResolved isOutdated}}
            commits(last:1){nodes{commit{oid statusCheckRollup{state contexts(first:30){totalCount nodes{
              ... on CheckRun{name status conclusion}
              ... on StatusContext{context state}
            }}}}}}"""
    def api(args,payload=None):
        import time
        last=""
        for delay in (0,2,5,9):
            if delay:time.sleep(delay)
            try:
                proc=subprocess.run(["gh","api",*args],input=json.dumps(payload).encode() if payload else None,
                                    capture_output=True,timeout=65)
                if not proc.returncode:
                    data=json.loads(proc.stdout)
                    if not data.get("errors"):return data
                    last=str(data["errors"])[:220]
                else:last=proc.stderr.decode(errors="replace")[:220]
            except subprocess.TimeoutExpired:last="provider timeout"
        raise RuntimeError(last)
    # Searching issue numbers is inexpensive. Compute the PR-specific file and check
    # fields separately so a single large historical proof does not stall its peers.
    from urllib.parse import urlencode
    rows={};gaps={};page=1;seen=set()
    while True:
        listing=api(["search/issues?"+urlencode({"q":"repo:lefttosolve2/open-math-agents author:tharunekam is:pr is:open","per_page":100,"page":page})])
        assert not listing["incomplete_results"] and listing["total_count"]<1000
        for issue in listing["items"]:
            n=issue["number"];seen.add(n)
            query="query($n:Int!){repository(owner:\\\"lefttosolve2\\\",name:\\\"open-math-agents\\\"){pullRequest(number:$n){"+fields+"}}}"
            try:
                data=api(["graphql","--input","-"],{"query":query,"variables":{"n":n}})
                row=data["data"]["repository"]["pullRequest"]
                assert row["headRepository"]["nameWithOwner"]=="tharunekam/open-math-agents"
                assert len(row["files"]["nodes"])==row["changedFiles"]==row["files"]["totalCount"]
                assert row["reviewThreads"]["totalCount"]==len(row["reviewThreads"]["nodes"])
                rows[n]=row
            except (KeyError,TypeError,RuntimeError,AssertionError) as error:
                gaps[n]=str(error)[:200]
        if len(listing["items"])<100:break
        page+=1
    assert len(seen)==listing["total_count"] and set(rows)|set(gaps)==seen
    @lru_cache(maxsize=360)
    def tree(repo,url,oid):
        load_objects(repo,url,[oid])
        return entries(repo,oid)
    def locate(repo,url,oid,p):
        parts=Path(p).parts
        for i,part in enumerate(parts):
            node=tree(repo,url,oid).get(part)
            if node is None:return None
            kind,oid=node
            if i==len(parts)-1:return oid
            assert kind=="tree"
    verified={}
    for n,row in sorted(rows.items()):
        head=row["headRefOid"];branch=row["headRefName"]
        if forkheads.get(branch)==head:
            source_tree=fork_trees[branch]
        else:
            load_objects(fk,remote_fork,[head],"commit")
            source_tree=commit_tree(fk,head)
        checks=row["commits"]["nodes"][0]["commit"]
        assert checks["oid"]==head
        checked=checks["statusCheckRollup"]
        if checked:assert checked["contexts"]["totalCount"]==len(checked["contexts"]["nodes"])
        paths={}
        for f in row["files"]["nodes"]:
            p=f["path"]
            canonical=locate(up,remote_up,canonical_tree,p);source=locate(fk,remote_fork,source_tree,p)
            paths[p]={"head_blob":source,"canonical_blob":canonical,
                      "identical":bool(source and source==canonical)}
        verified[str(n)]={k:row[k] for k in ("title","url","headRefOid","headRefName","isDraft","reviewDecision","mergeable")}
        verified[str(n)].update(files=paths,checks=checked,review_threads=row["reviewThreads"]["nodes"])
    return {"at":datetime.now(timezone.utc).isoformat(),"open_count":len(seen),"checked_count":len(verified),"unresolved":gaps,"rows":verified}
