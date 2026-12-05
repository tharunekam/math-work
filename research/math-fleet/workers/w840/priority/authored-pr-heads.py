"""Read all authored upstream PR heads and compare every changed path to canonical Git."""
from datetime import datetime,timezone
from functools import lru_cache
import json
from pathlib import Path
import subprocess

def compare_open_prs(up, fk, remote_up, remote_fork, canonical_tree, forkheads, fork_trees, functions):
    git,entries,load_objects=functions
    query="""query($cursor:String) {
      search(query:"repo:lefttosolve2/open-math-agents author:tharunekam is:pr is:open",type:ISSUE,first:30,after:$cursor) {
        issueCount pageInfo {hasNextPage endCursor}
        nodes {... on PullRequest {
          number title url headRefOid headRefName baseRefName isDraft reviewDecision mergeable
          headRepository {nameWithOwner} changedFiles files(first:100){totalCount nodes{path}}
          reviewThreads(first:50){totalCount nodes{isResolved isOutdated}}
          commits(last:1){nodes{commit{oid statusCheckRollup{state contexts(first:30){totalCount nodes{
            ... on CheckRun{name status conclusion}
            ... on StatusContext{context state}
          }}}}}}
        }}
      }
    }"""
    cursor=None;rows={};totals=set()
    while True:
        body=json.dumps({"query":query,"variables":{"cursor":cursor}}).encode()
        proc=subprocess.run(["gh","api","graphql","--input","-"],input=body,capture_output=True,timeout=55)
        if proc.returncode:raise RuntimeError(proc.stderr.decode()[:600])
        data=json.loads(proc.stdout)
        assert not data.get("errors"),data.get("errors")
        page=data["data"]["search"];totals.add(page["issueCount"])
        for row in page["nodes"]:
            assert row["headRepository"]["nameWithOwner"]=="tharunekam/open-math-agents"
            assert len(row["files"]["nodes"])==row["changedFiles"]==row["files"]["totalCount"]
            assert row["reviewThreads"]["totalCount"]==len(row["reviewThreads"]["nodes"])
            rows[row["number"]]=row
        if not page["pageInfo"]["hasNextPage"]:break
        cursor=page["pageInfo"]["endCursor"]
    assert totals=={len(rows)}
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
            load_objects(fk,remote_fork,[head])
            source_tree=git(fk,"show","-s","--format=%T",head).decode().strip()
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
    return {"at":datetime.now(timezone.utc).isoformat(),"open_count":len(rows),"rows":verified}
