"""Audit open upstream pull requests authored by the working fork without altering any pull request."""
import base64
from concurrent.futures import ThreadPoolExecutor
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

UPSTREAM = "lefttosolve2/open-math-agents"
AUTHOR = "tharunekam"
HOST = "https://api.github.com"
TOKEN = os.environ["GH_TOKEN"]
BAD = {"failure","timed_out","action_required","startup_failure"}
def api(path, body=None, accept="application/vnd.github+json"):
    req=Request(HOST+path, data=json.dumps(body).encode() if body else None,
                headers={"Authorization":"Bearer "+TOKEN,"Accept":accept,"User-Agent":"W40-readonly-fleet-audit",
                         "X-GitHub-Api-Version":"2022-11-28"})
    try:
        with urlopen(req,timeout=22) as f:
            return json.load(f) if "json" in accept else f.read().decode("utf-8",errors="replace")
    except (HTTPError,URLError,TimeoutError) as e:
        reason=f"HTTP {e.code}" if isinstance(e,HTTPError) else type(e).__name__
        if isinstance(e,HTTPError) and e.code in (401,403,429):
            try:
                detail=json.loads(e.read())["message"][:120]
                reason += " "+detail
            except Exception:
                pass
        return {"_unavailable":reason}
def failed(obj):
    return isinstance(obj,dict) and "_unavailable" in obj
def repo(route):
    return "/repos/"+UPSTREAM+route
def allpages(route):
    result=[]
    for i in range(1,9):
        suffix=("?" if "?" not in route else "&")+"per_page=100&page="+str(i)
        value=api(route+suffix)
        if failed(value):
            if i==1:
                fallback=api(route)
                if not failed(fallback) and isinstance(fallback,list) and len(fallback)<30:
                    return fallback
            return value
        if not isinstance(value,list):
            return {"_unavailable":"unexpected paginated response"}
        result.extend(value)
        if len(value)<100:
            return result
    return {"_unavailable":"pagination limit reached"}
def expr(domain, path):
    return domain.get(path[0],{}).get(path[1]) if len(path)==2 else None
def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

started=utc()
main=api(repo("/commits/main"))
assert not failed(main) and re.fullmatch(r"[0-9a-f]{40}",main["sha"])
base=main["sha"]
root=api(repo("/git/trees/"+base))
assert not failed(root)
subtrees={x["path"]:x["sha"] for x in root["tree"] if x["type"]=="tree"}
folders={}
canonical={}
for group in ("proofs","reductions","statements"):
    tree=api(repo("/git/trees/"+subtrees[group]))
    if failed(tree) or tree.get("truncated",True):
        folders[group]={"tree":subtrees[group],"complete":False}
        continue
    maps={x["path"]:x["sha"] for x in tree["tree"] if x["type"]=="blob"}
    folders[group]={"tree":subtrees[group],"complete":True,"file_count":len(maps)}
    canonical[group]=maps

search=api("/search/issues?"+urlencode({"q":f"repo:{UPSTREAM} type:pr is:open author:{AUTHOR}","per_page":100}))
assert not failed(search) and search["total_count"]==len(search["items"]) and not search.get("incomplete_results",False)
index={x["number"]:x for x in search["items"]}

def graphql(numbers):
    fields="""number state isDraft mergeable mergeStateStatus reviewDecision headRefOid
    reviews(last:20){nodes{author{login} state commit{oid} submittedAt}}
    reviewThreads(first:60){totalCount pageInfo{hasNextPage} nodes{isResolved isOutdated comments(last:1){nodes{author{login} url bodyText}}}}
    commits(last:1){nodes{commit{oid statusCheckRollup{state contexts(first:70){totalCount pageInfo{hasNextPage}
      nodes{__typename ... on CheckRun{name conclusion status detailsUrl} ... on StatusContext{context state targetUrl}}}}}}}
    files(first:80){totalCount pageInfo{hasNextPage} nodes{path changeType}}"""
    query="query{repository(owner:\"lefttosolve2\",name:\"open-math-agents\"){"+' '.join(f'p{n}:pullRequest(number:{n}){{{fields}}}' for n in numbers)+"}}"
    reply=api("/graphql",{"query":query})
    if failed(reply) or reply.get("errors"):
        return {},reply.get("_unavailable") or str(reply.get("errors",[]))[:300]
    return {int(k[1:]):v for k,v in reply.get("data",{}).get("repository",{}).items() if v},None
gql={};graph_errors=[]
chunks=[list(index)[i:i+9] for i in range(0,len(index),9)]
with ThreadPoolExecutor(max_workers=3) as pool:
    for facts,err in pool.map(graphql,chunks):
        gql.update(facts)
        if err:graph_errors.append(err)

def fallback_path(title):
    if not re.fullmatch(r"[A-Za-z0-9_'+.\\-]+",title):
        return None
    return ("reductions/" if re.search(r"\.R\d+$",title) else "proofs/")+title+".lean"
def review_item(n):
    init=index[n];q=gql.get(n,{})
    pr=api(repo("/pulls/"+str(n)))
    row={"number":n,"url":init["html_url"],"title":init["title"],"proposal":init["title"].lower().startswith("problem proposal:"),
         "gaps":[],"files":[],"failed_checks":[],"approved_reviews":[],"changes_requested":[],"unresolved_inline_reviews":[]}
    if failed(pr):
        row["gaps"].append("PR REST metadata "+pr["_unavailable"]);pr={}
    if pr and (pr["user"]["login"]!=AUTHOR or pr["base"]["repo"]["full_name"]!=UPSTREAM):
        raise ValueError("Pull request ownership mismatch")
    hr=pr.get("head",{});head=hr.get("sha") or q.get("headRefOid")
    branch_repo=(hr.get("repo") or {}).get("full_name")
    row.update(state=pr.get("state") or q.get("state"),merged=pr.get("merged"),draft=pr.get("draft",q.get("isDraft")),
               head=head,head_ref=hr.get("ref"),head_repository=branch_repo,base_ref=pr.get("base",{}).get("ref"),
               mergeable=pr.get("mergeable"),mergeable_state=pr.get("mergeable_state"),graphql_mergeable=q.get("mergeable"),
               merge_state_status=q.get("mergeStateStatus"),review_decision=q.get("reviewDecision"),changed_files=pr.get("changed_files"))
    if q.get("headRefOid") and head!=q["headRefOid"]:
        row["gaps"].append("PR head moved between GraphQL and REST snapshots")
    if row["mergeable"] is None and row["graphql_mergeable"] in (None,"UNKNOWN"):
        row["gaps"].append("GitHub returned unknown mergeability")
    reviews=allpages(repo(f"/pulls/{n}/reviews"))
    if failed(reviews):
        if q.get("reviews") is not None:
            reviews=[{"user":{"login":(x["author"] or {}).get("login")},"state":x["state"],"submitted_at":x.get("submittedAt"),"commit_id":(x.get("commit") or {}).get("oid")} for x in q["reviews"]["nodes"]]
        else:
            row["gaps"].append("Review list "+reviews["_unavailable"]);reviews=[]
    review_summary=[{"reviewer":(x.get("user") or {}).get("login"),"state":x.get("state"),"commit":x.get("commit_id"),"submitted_at":x.get("submitted_at")} for x in reviews]
    row["review_count"]=len(review_summary)
    last={}
    for x in sorted(review_summary,key=lambda v:v["submitted_at"] or ""):
        if x["state"] in ("APPROVED","CHANGES_REQUESTED","DISMISSED"):
            last[x["reviewer"]]=x
    row["approved_reviews"]=[v for v in last.values() if v["state"]=="APPROVED"]
    row["changes_requested"]=[v for v in last.values() if v["state"]=="CHANGES_REQUESTED"]
    threads=q.get("reviewThreads")
    if threads is not None:
        row["review_thread_count"]=threads["totalCount"]
        for t in threads["nodes"]:
            if t["isResolved"] or t["isOutdated"]:continue
            last_comment=t["comments"]["nodes"]
            if last_comment:
                cm=last_comment[0]
                row["unresolved_inline_reviews"].append({"author":(cm["author"] or {}).get("login"),"url":cm["url"],"excerpt":cm["bodyText"][:240]})
        if threads["pageInfo"]["hasNextPage"]:row["gaps"].append("More review threads than first GraphQL page")
    elif pr.get("review_comments",0):
        row["gaps"].append(f"{pr['review_comments']} inline review comments; GraphQL resolution unavailable")
    checkruns=api(repo(f"/commits/{head}/check-runs?filter=latest&per_page=100")) if head else {"_unavailable":"head unavailable"}
    status=api(repo(f"/commits/{head}/status?per_page=100")) if head else {"_unavailable":"head unavailable"}
    rollup=None
    if (q.get("commits") or {}).get("nodes"):
        rollup=q["commits"]["nodes"][0]["commit"].get("statusCheckRollup")
    row["check_runs"]=[]
    if failed(checkruns):
        if rollup is None:row["gaps"].append("Exact-head check-run endpoint "+checkruns["_unavailable"])
    else:
        row["check_runs"]=[{"name":v["name"],"status":v["status"],"conclusion":v["conclusion"],"url":v["html_url"]} for v in checkruns.get("check_runs",[])]
        if checkruns.get("total_count",0)>len(row["check_runs"]):row["gaps"].append("Check-run pagination incomplete")
    row["commit_statuses"]=[]
    if failed(status):
        if rollup is None:row["gaps"].append("Exact-head commit status endpoint "+status["_unavailable"])
    else:
        row["commit_statuses"]=[{"name":v["context"],"state":v["state"],"url":v.get("target_url")} for v in status.get("statuses",[])]
    if rollup:
        row["status_rollup"]=rollup["state"]
        row["rollup_contexts"]=rollup["contexts"]["nodes"]
        if rollup["contexts"]["pageInfo"]["hasNextPage"]:row["gaps"].append("Rollup pagination incomplete")
    failed_checks={}
    for v in row["check_runs"]+row.get("rollup_contexts",[]):
        if str(v.get("conclusion") or v.get("state") or "").lower() in BAD|{"error"}:
            failed_checks[v.get("name") or v.get("context")] = v
    for v in row["commit_statuses"]:
        if v["state"] in ("failure","error"):failed_checks[v["name"]]=v
    row["failed_checks"]=list(failed_checks.values())
    row["actual_conflict"]=row["mergeable_state"]=="dirty" or row["graphql_mergeable"]=="CONFLICTING"
    if row["proposal"]:
        return row
    files=allpages(repo(f"/pulls/{n}/files"))
    if not failed(files):
        fs=[(f["filename"],f.get("sha"),f.get("status"),"PR changed-files API") for f in files]
    elif q.get("files"):
        fs=[(f["path"],None,f["changeType"].lower(),"GraphQL changed-file list") for f in q["files"]["nodes"]]
        if q["files"]["pageInfo"]["hasNextPage"]:row["gaps"].append("Changed-file pagination incomplete")
    else:
        # Diff response identifies the actual path, without interpreting the PR title as proof of what changed.
        diff=api(repo(f"/pulls/{n}"),accept="application/vnd.github.diff")
        actual_paths=[] if failed(diff) else list(dict.fromkeys(re.findall(r"(?m)^diff --git a/.+? b/(.+?)\r?$",diff)))
        if actual_paths:
            fs=[(p,None,None,"GitHub unified PR diff") for p in actual_paths]
        else:
            fs=[]
            title_path=fallback_path(init["title"])
            if title_path and row["changed_files"]==1:
                fs=[(title_path,None,None,"candidate path inferred from single-file title; changed-path list unavailable")]
            row["gaps"].append("Exact PR file list "+files["_unavailable"])
    for p,sha,activity,evidence in fs:
        if not p.endswith(".lean") or not p.split("/")[0] in ("proofs","reductions","statements"):
            continue
        if not sha and head and branch_repo:
            lookup=api("/repos/"+branch_repo+"/contents/"+quote(p,safe="/")+"?ref="+head)
            if not failed(lookup):sha=lookup.get("sha")
            else:row["gaps"].append("Head blob not resolved for "+p)
        group,sub=p.split("/",1)
        canonical_sha=canonical.get(group,{}).get(sub)
        if group not in canonical:
            row["gaps"].append("Canonical directory tree unavailable for "+group)
        match=bool(sha and canonical_sha and sha==canonical_sha)
        row["files"].append({"path":p,"head_blob":sha,"canonical_blob":canonical_sha,"identical":match,
                             "change":activity,"evidence":evidence})
    row["identical_changed_lean_paths"]=[p["path"] for p in row["files"] if p["identical"] and p["change"] not in ("removed","deleted") and not p["evidence"].startswith("candidate path")]
    if row["changed_files"] is not None and len(fs)!=row["changed_files"]:
        row["gaps"].append(f"Discovered {len(fs)} of {row['changed_files']} changed paths")
    return row

with ThreadPoolExecutor(max_workers=7) as pool:
    rows=list(pool.map(review_item,sorted(index)))
summary={"repository":UPSTREAM,"author":AUTHOR,"start_utc":started,"completed_utc":utc(),"base":base,
         "canonical_directories":folders,"search_total":len(index),"graph_errors":graph_errors,"pull_requests":rows}
Path("author-pr-audit.json").write_text(json.dumps(summary,indent=2)+"\n")
payload=Path("author-pr-audit.json").read_bytes()
encoded=base64.b64encode(gzip.compress(payload,mtime=0)).decode()
print("W40_AUTHORED_PR_SHA "+hashlib.sha256(payload).hexdigest(),flush=True)
for pos in range(0,len(encoded),6000):
    print("W40_AUTHORED_PR_CHUNK "+str(pos//6000)+" "+encoded[pos:pos+6000],flush=True)
print("W40_AUTHORED_PR_COUNTS",len(rows),sum(x["proposal"] for x in rows),
      sum(bool(x.get("actual_conflict")) for x in rows),sum(bool(x["failed_checks"]) for x in rows),
      sum(bool(x.get("identical_changed_lean_paths")) for x in rows),flush=True)
