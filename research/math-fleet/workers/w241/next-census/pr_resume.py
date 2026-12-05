"""Read actual PR paths in the upstream and fork, resuming by immutable database cursors."""
import datetime as dt
import gzip
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path("filings")
STATE = ROOT / "state.json.gz"
OWNERS = ["tharunekam", "lefttosolve2"]
REPO = "open-math-agents"
STAGES = [(owner,state,order,direction,delta) for owner in OWNERS for state,order,direction,delta in
          [("OPEN","CREATED_AT","ASC",None),("MERGED","UPDATED_AT","DESC","merged"),("OPEN","UPDATED_AT","DESC","updated")]]
FIELDS = """id number state headRefOid createdAt updatedAt mergedAt changedFiles author{login}
  files(first:$fileCount){nodes{path} pageInfo{hasNextPage endCursor}}"""
PAGES = """query($o:String!,$r:String!,$s:PullRequestState!,$order:IssueOrderField!,$dir:OrderDirection!,$after:String,$size:Int!,$fileCount:Int!){
  repository(owner:$o,name:$r){pullRequests(first:$size,after:$after,states:[$s],orderBy:{field:$order,direction:$dir}){
  totalCount pageInfo{hasNextPage endCursor} nodes{"""+FIELDS+"""}}} rateLimit{remaining cost resetAt}}"""
EXTRA = """query($o:String!,$r:String!,$n:Int!,$after:String!){repository(owner:$o,name:$r){pullRequest(number:$n){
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

def current_count(owner,state,phase,cut):
    terms=[f"repo:{owner}/{REPO}","is:pr","is:"+state.lower()]
    if phase=="merged": terms.append("merged:>="+cut.strftime("%Y-%m-%d"))
    if phase=="updated":terms.append("updated:>="+cut.strftime("%Y-%m-%dT%H:%M:%SZ"))
    q=" ".join(terms)
    p=subprocess.run(["gh","api","--method","GET","search/issues","-f","q="+q,"-f","per_page=1"],capture_output=True,timeout=35)
    if p.returncode:return None
    d=json.loads(p.stdout)
    if d.get("incomplete_results") is not False or type(d.get("total_count")) is not int:return None
    return {"query":q,"total":d["total_count"],"observed":now().isoformat()}

def graph(query,variables,deadline):
    for wait in [0,2,5]:
        if time.monotonic()+wait+12>deadline:
            raise TimeoutError("checkpoint before next GraphQL call")
        time.sleep(wait)
        result=subprocess.run(["gh","api","graphql","--input","-"],input=json.dumps({"query":query,"variables":variables}).encode(),
                              capture_output=True,timeout=95)
        if result.returncode==0:
            data=json.loads(result.stdout)
            if not data.get("errors") and data.get("data",{}).get("repository") is not None:
                rate=data["data"]["rateLimit"]
                if rate["remaining"]<max(5,rate["cost"]+1):
                    raise TimeoutError("API budget; retry after "+rate["resetAt"])
                return data["data"]["repository"]
        last=result.stderr.decode(errors="replace")[:220]+" "+result.stdout.decode(errors="replace")[:220]
        if "variableMismatch" in last or "Type mismatch on variable" in last:
            raise ValueError("invalid query schema: "+last)
    raise ProviderBusy("GraphQL did not return complete data: "+last)
def rest_paths(owner,p,deadline):
    if time.monotonic()+60>deadline:
        raise TimeoutError("checkpoint before REST files recovery")
    prefix=f"repos/{owner}/{REPO}/pulls/{p['number']}"
    meta=json.loads(subprocess.check_output(["gh","api",prefix],timeout=60))
    if meta["head"]["sha"]!=p["headRefOid"]:
        raise TimeoutError("PR head changed during deep pagination; retry at unchanged cursor")
    raw=subprocess.check_output(["gh","api","--paginate",prefix+"/files?per_page=100","--jq",".[].filename"],timeout=150)
    return raw.decode().splitlines()
def page(owner,stage,order,direction,after,deadline):
    variables={"o":owner,"r":REPO,"s":stage,"order":order,"dir":direction,"after":after}
    for size,depth in [(80,32),(24,12),(5,4)]:
        try:
            return graph(PAGES,{**variables,"size":size,"fileCount":depth},deadline)["pullRequests"]
        except ProviderBusy as exc:
            print(f"Retrying a smaller page after an unavailable {size}-PR query",str(exc)[:90],flush=True)
    lean=PAGES.replace(",$fileCount:Int!","").replace("files(first:$fileCount){nodes{path} pageInfo{hasNextPage endCursor}}","")
    return graph(lean,{**variables,"size":25},deadline)["pullRequests"]

def files(owner,p,deadline):
    if "files" not in p:
        rows=rest_paths(owner,p,deadline)
        if len(rows)!=p["changedFiles"] or len(rows)!=len(set(rows)):raise ValueError("incomplete fallback files")
        return rows
    a=p["files"]; rows=[f["path"] for f in a["nodes"]]; info=a["pageInfo"]
    while info["hasNextPage"]:
        d=graph(EXTRA,{"o":owner,"r":REPO,"n":p["number"],"after":info["endCursor"]},deadline)["pullRequest"]
        if d["headRefOid"]!=p["headRefOid"]:
            raise TimeoutError("PR head changed during deep pagination; retry at unchanged cursor")
        rows.extend(x["path"] for x in d["files"]["nodes"])
        info=d["files"]["pageInfo"]
    if len(rows)!=p["changedFiles"] or len(set(rows))!=len(rows):
        rows=rest_paths(owner,p,deadline)
    if len(rows)!=p["changedFiles"] or len(set(rows))!=len(rows):
        raise ValueError(f"incomplete files for immutable {owner} PR {p['number']} head {p['headRefOid']}")
    return rows
def main():
    deadline=time.monotonic()+610
    if STATE.exists():
        s=json.loads(gzip.decompress(STATE.read_bytes()))
    else:
        s={"schema":1,"began":now().isoformat(),"stage":0,"after":None,"records":{o:{} for o in OWNERS},"stages":{},"pages":0}
    initial_pages=s["pages"]
    why=None
    try:
        while s["stage"]<len(STAGES) and time.monotonic()+20<deadline:
            owner,state,order,direction,phase=STAGES[s["stage"]]
            key=owner+"-"+(phase or "all-open")
            cut=None if phase is None else stamp(s["began"])-(dt.timedelta(hours=48) if phase=="merged" else dt.timedelta(minutes=2))
            if key not in s["stages"] and owner=="tharunekam":
                count=current_count(owner,state,phase,cut)
                if count is not None and count["total"]==0:
                    s["stages"][key]={"initial_total":0,"last_total":0,"pages":1,"rows":0,"paths":0,
                                      "empty_repository_query":count,"completed_at":now().isoformat()}
                    s["stage"]+=1
                    s["pages"]+=1
                    continue
            data=page(owner,state,order,direction,s["after"],deadline)
            stage=s["stages"].setdefault(key,{"initial_total":data["totalCount"],"pages":0,"rows":0,"paths":0})
            updates={}; last=False
            for p in data["nodes"]:
                if cut and stamp(p["updatedAt"])<cut:
                    last=True
                    break
                if state=="MERGED" and stamp(p["mergedAt"])<cut:
                    continue
                paths=files(owner,p,deadline)
                updates[str(p["number"])]=[p["state"],p["headRefOid"],p["author"]["login"] if p["author"] else None,
                                            p["updatedAt"],p["mergedAt"],paths]
            s["records"][owner].update(updates)
            s["pages"]+=1
            stage["pages"]+=1
            stage["rows"]+=len(updates)
            stage["paths"]+=sum(len(v[-1]) for v in updates.values())
            stage["last_total"]=data["totalCount"]
            if last or not data["pageInfo"]["hasNextPage"]:
                stage["completed_at"]=now().isoformat()
                s["stage"]+=1
                s["after"]=None
            else:
                s["after"]=data["pageInfo"]["endCursor"]
            if s["pages"]%8==0:
                save(s)
                print(key,"validated pages",stage["pages"],"PRs",stage["rows"],"actual paths",stage["paths"],flush=True)
    except (TimeoutError,subprocess.TimeoutExpired,ProviderBusy) as exc:
        why=str(exc)[:260]
    finally:
        s["last_pass"]=now().isoformat()
        s["pause_reason"]=why
        s["complete"]=s["stage"]==len(STAGES)
        save(s)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"],"a") as out:
                print("complete="+str(s["complete"]).lower(),file=out)
                print("progress="+str(s["pages"]>initial_pages).lower(),file=out)
        print("complete",s["complete"],"stage",s["stage"],"pages",s["pages"],"reason",why,flush=True)
if __name__=="__main__":
    main()
