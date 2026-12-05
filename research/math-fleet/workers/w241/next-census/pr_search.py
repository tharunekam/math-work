"""Read actual PR files from search's creation-ordered feed and direct immutable PR nodes."""
import datetime as dt
import gzip
import json
import os
from pathlib import Path
import subprocess
import time

ROOT=Path("filings")
STATE=ROOT/"state.json.gz"
OWNERS=["tharunekam","lefttosolve2"]
REPO="open-math-agents"
STAGES=[(o,s,p) for o in OWNERS for s,p in [("OPEN",None),("MERGED","merged"),("OPEN","updated")]]
FIELDS="""id number state headRefOid baseRefName changedFiles updatedAt mergedAt author{login}
  files(first:24){nodes{path} pageInfo{hasNextPage endCursor}}"""
NODES="""query($ids:[ID!]!){nodes(ids:$ids){... on PullRequest{"""+FIELDS+"""}} rateLimit{remaining cost resetAt}}"""
EXTRA="""query($o:String!,$r:String!,$n:Int!,$after:String!){repository(owner:$o,name:$r){pullRequest(number:$n){
  headRefOid files(first:100,after:$after){nodes{path} pageInfo{hasNextPage endCursor}}}} rateLimit{remaining cost resetAt}}"""
def now():
    return dt.datetime.now(dt.timezone.utc)
def stamp(s):
    return dt.datetime.fromisoformat(s.replace("Z","+00:00"))
def save(data):
    ROOT.mkdir(exist_ok=True)
    tmp=STATE.with_suffix(".new")
    tmp.write_bytes(gzip.compress(json.dumps(data,separators=(",",":")).encode(),compresslevel=4,mtime=0))
    tmp.replace(STATE)
class ProviderBusy(RuntimeError):
    pass

def graph(query,variables,deadline):
    for wait in [0,2,5]:
        if time.monotonic()+wait+12>deadline:
            raise TimeoutError("checkpoint before next GraphQL call")
        time.sleep(wait)
        result=subprocess.run(["gh","api","graphql","--input","-"],input=json.dumps({"query":query,"variables":variables}).encode(),
                              capture_output=True,timeout=95)
        if result.returncode==0:
            data=json.loads(result.stdout)
            if not data.get("errors") and data.get("data") and ("nodes" in data["data"] or data["data"].get("repository") is not None):
                rate=data["data"]["rateLimit"]
                if rate["remaining"]<max(5,rate["cost"]+1):
                    raise TimeoutError("API budget; retry after "+rate["resetAt"])
                return data["data"].get("repository",data["data"])
        last=result.stderr.decode(errors="replace")[:220]+" "+result.stdout.decode(errors="replace")[:220]
        if "variableMismatch" in last or "Type mismatch on variable" in last:
            raise ValueError("invalid query schema: "+last)
    raise ProviderBusy("GraphQL did not return complete data: "+last)
def search(owner,state,phase,cut,since,ceiling,page_num=1):
    # Moving the inclusive creation timestamp avoids the 1,000-result search cap.
    # The last timestamp is deliberately re-read, so its ties cannot drop out.
    q=f"repo:{owner}/{REPO} is:pr is:{state.lower()} created:{since}..{ceiling}"
    if phase=="merged": q+=" merged:>="+cut.strftime("%Y-%m-%dT%H:%M:%SZ")
    if phase=="updated": q+=" updated:>="+cut.strftime("%Y-%m-%dT%H:%M:%SZ")
    projection="{total_count,incomplete_results,items:[.items[]|{number,node_id,created_at,updated_at}]}"
    for delay in [0,3,10]:
        time.sleep(delay)
        proc=subprocess.run(["gh","api","--method","GET","search/issues","-f","q="+q,"-f","sort=created",
            "-f","order=asc","-f","per_page=100","-f","page="+str(page_num),"--jq",projection],
            capture_output=True,timeout=70)
        if proc.returncode==0:
            row=json.loads(proc.stdout)
            if row["incomplete_results"] is False:return row
        err=proc.stderr.decode(errors="replace")[:160]
    raise ProviderBusy("GitHub search unavailable or incomplete: "+err)

def rest_info(owner,meta):
    stem=f"repos/{owner}/{REPO}/pulls/{meta['number']}"
    selector="{number,node_id,state,merged_at,updated_at,head:.head.sha,base:.base.ref,author:.user.login,changed_files}"
    p=subprocess.run(["gh","api",stem,"--jq",selector],capture_output=True,timeout=80)
    if p.returncode:raise ProviderBusy("metadata recovery failed: "+p.stderr.decode(errors="replace")[:120])
    v=json.loads(p.stdout)
    if v["node_id"]!=meta["node_id"]:raise ValueError("immutable PR node mismatch")
    return {"id":v["node_id"],"number":v["number"],"state":"MERGED" if v["merged_at"] else v["state"].upper(),
            "headRefOid":v["head"],"baseRefName":v["base"],"author":{"login":v["author"]},
            "updatedAt":v["updated_at"],"mergedAt":v["merged_at"],"changedFiles":v["changed_files"]}

def direct_nodes(metas,deadline):
    ds=graph(NODES,{"ids":[x["node_id"] for x in metas]},deadline)["nodes"]
    if len(ds)!=len(metas) or any(not d or d["id"]!=x["node_id"] or d["number"]!=x["number"] for d,x in zip(ds,metas)):
        raise ProviderBusy("a direct PR node was unavailable")
    return ds

def actual_nodes(owner,metas,deadline):
    if not metas:return
    try:
        yield from direct_nodes(metas,deadline)
        return
    except ProviderBusy:
        pass
    # A failed direct probe distinguishes an unavailable GraphQL backend from
    # a node batch that merely needs splitting. REST receipts advance individually.
    if len(metas)>1:
        try:
            first=direct_nodes(metas[:1],deadline)[0]
        except ProviderBusy:
            pass
        else:
            yield first
            middle=1+(len(metas)-1)//2
            yield from actual_nodes(owner,metas[1:middle],deadline)
            yield from actual_nodes(owner,metas[middle:],deadline)
            return
    for meta in metas:
        if time.monotonic()+35>deadline:raise TimeoutError("checkpoint before individual immutable path lookup")
        yield rest_info(owner,meta)

def rest_paths(owner,p,deadline):
    if time.monotonic()+35>deadline:raise TimeoutError("checkpoint before exact REST diff")
    stem=f"repos/{owner}/{REPO}/pulls/{p['number']}"
    raw=subprocess.run(["gh","api","--paginate",stem+"/files?per_page=100","--jq",".[].filename"],
                       capture_output=True,timeout=100)
    if raw.returncode:raise ProviderBusy("path recovery failed: "+raw.stderr.decode(errors="replace")[:120])
    # A second head check binds all REST file pages to this exact revision.
    head=subprocess.run(["gh","api",stem,"--jq",".head.sha"],capture_output=True,timeout=50)
    if head.returncode or head.stdout.decode().strip()!=p["headRefOid"]:
        raise ProviderBusy("PR head changed during REST path recovery")
    return raw.stdout.decode().splitlines()

def files(owner,p,deadline):
    a=p.get("files")
    if a is None: rows=rest_paths(owner,p,deadline)
    else:
        rows=[f["path"] for f in a["nodes"]]; info=a["pageInfo"]
        while info["hasNextPage"]:
            v=graph(EXTRA,{"o":owner,"r":REPO,"n":p["number"],"after":info["endCursor"]},deadline)["pullRequest"]
            if v["headRefOid"]!=p["headRefOid"]:raise ProviderBusy("PR head changed during path pagination")
            rows.extend(x["path"] for x in v["files"]["nodes"]);info=v["files"]["pageInfo"]
        if len(rows)!=p["changedFiles"] or len(set(rows))!=len(rows):rows=rest_paths(owner,p,deadline)
    if len(rows)!=p["changedFiles"] or len(set(rows))!=len(rows):
        raise ValueError("incomplete changed files for "+owner+"#"+str(p["number"])+" "+p["headRefOid"])
    return rows

def main():
    deadline=time.monotonic()+600
    if STATE.exists():s=json.loads(gzip.decompress(STATE.read_bytes()))
    else:s={"schema":1,"began":now().isoformat(),"stage":0,"after":None,"records":{o:{} for o in OWNERS},"stages":{},"pages":0}
    before=sum(len(v) for v in s["records"].values()),s["pages"]
    why=None
    try:
        while s["stage"]<len(STAGES) and time.monotonic()+25<deadline:
            owner,state,phase=STAGES[s["stage"]]
            key=owner+"-"+(phase or "all-open"); cut=None if phase is None else stamp(s["began"])-(dt.timedelta(hours=48) if phase=="merged" else dt.timedelta(minutes=2))
            stage=s["stages"].setdefault(key,{"pages":0,"rows":0,"paths":0})
            if s.get("after") and not stage.get("search_since"):raise ValueError("cannot reinterpret an opaque prior cursor")
            since=stage.setdefault("search_since","2008-01-01T00:00:00Z")
            ceiling=stage.setdefault("creation_ceiling",now().strftime("%Y-%m-%dT%H:%M:%SZ"))
            tie_page=stage.get("tie_page",1)
            listing=search(owner,state,phase,cut,since,ceiling,tie_page)
            stage.setdefault("initial_total",listing["total_count"]);stage["last_query_total"]=listing["total_count"]
            meta=listing["items"]
            # Mixed states are possible at the boundary of the public search index. The actual
            # head and state come from the PullRequest node, and are retained with the file list.
            if any(stamp(v["created_at"])>stamp(w["created_at"]) for v,w in zip(meta,meta[1:])):
                raise ValueError("nonmonotone creation order")
            new=[v for v in meta if str(v["number"]) not in stage.get("page_done",{})]
            for i in range(0,len(new),35):
                chunk=new[i:i+35]
                if time.monotonic()+25>deadline:raise TimeoutError("checkpoint after verified PR group")
                for p in actual_nodes(owner,chunk,deadline):
                    n=str(p["number"]);paths=files(owner,p,deadline)
                    s["records"][owner][n]=[p["state"],p["headRefOid"],p["author"]["login"] if p["author"] else None,
                        p["updatedAt"],p["mergedAt"],paths]
                    stage.setdefault("page_done",{})[n]=True
                    stage["rows"]+=1;stage["paths"]+=len(paths)
                    if stage["rows"]%10==0:save(s)
                save(s)
            s["pages"]+=1;stage["pages"]+=1
            if len(meta)<100:
                stage["completed_at"]=now().isoformat();stage.pop("page_done",None)
                s["stage"]+=1;s["after"]=None
            else:
                boundary=meta[-1]["created_at"]
                stage["page_done"]={str(v["number"]):True for v in meta if v["created_at"]==boundary}
                if boundary==since:
                    if tie_page>=10:raise ValueError("more than 1000 PRs in one creation second")
                    stage["tie_page"]=tie_page+1
                else:stage["tie_page"]=1
                stage["search_since"]=boundary
            save(s)
            print(key,"pages",stage["pages"],"validated PRs",stage["rows"],"paths",stage["paths"],flush=True)
            time.sleep(2.1)
    except (TimeoutError,subprocess.TimeoutExpired,ProviderBusy) as exc:why=str(exc)[:260]
    finally:
        s["last_pass"]=now().isoformat();s["pause_reason"]=why;s["complete"]=s["stage"]==len(STAGES);save(s)
        progress=(sum(len(v) for v in s["records"].values()),s["pages"])!=before
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"],"a") as out:
                print("complete="+str(s["complete"]).lower(),file=out);print("progress="+str(progress).lower(),file=out)
        print("complete",s["complete"],"stage",s["stage"],"pages",s["pages"],"reason",why,flush=True)
if __name__=="__main__":main()
