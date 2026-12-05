"""Read-only availability audit of adjacent cash-prize-family steps. No claims are issued."""
import datetime as dt
import json
import os
from pathlib import Path
import re
import subprocess
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from urllib.error import HTTPError, URLError

OUT = Path("scouting")
OUT.mkdir(exist_ok=True)
BASE = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1."
TARGETS = [BASE + "H" + str(h) for h in (1, 3, 4)]
PATHS = set()
for target in TARGETS:
    PATHS.add("proofs/" + target + ".lean")
    PATHS.update("reductions/" + target + ".R" + str(k) + ".lean" for k in range(1, 5))
    for part in re.finditer(r"\.R\d+\.H\d+", target):
        PATHS.add("proofs/" + target[:part.start()] + ".lean")
PATHS = sorted(PATHS)

def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])

def put(name, value):
    (OUT / (name + ".json")).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def get(url, payload=None):
    headers={"User-Agent":"math-work-research-audit/1"}
    if url.startswith("https://api.github.com/"):
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    data=None
    if payload is not None:
        headers["Content-Type"]="application/json"
        data=json.dumps(payload).encode()
    for attempt in range(3):
        try:
            with urlopen(Request(url,data=data,headers=headers),timeout=45) as r:
                return json.load(r)
        except HTTPError as err:
            if err.code not in (429,500,502,503,504) or attempt==2:
                reason = err.read().decode(errors="replace")[:300]
                raise ValueError(f"{url.split('?')[0]} HTTP {err.code}: {reason}") from err
            time.sleep(int(err.headers.get("Retry-After","0")) or 3*(attempt+1))
        except (URLError, TimeoutError):
            if attempt == 2: raise
            time.sleep(3*(attempt+1))

def tree(repo, ref, *paths):
    rows={}
    for raw in git(repo,"ls-tree","-rz",ref,"--",*paths).split(b"\0"):
        if raw:
            meta,path=raw.decode().split("\t",1)
            rows[path]=meta.split()[2]
    return rows

TREE_CACHE={}
def related_files(repo, ref):
    found={}
    for raw in git(repo,"ls-tree","-z",ref,"--","proofs","reductions").split(b"\0"):
        if not raw:continue
        meta,folder=raw.decode().split("\t",1)
        tree_id=meta.split()[2]; key=(repo,folder,tree_id)
        if key not in TREE_CACHE:
            relevant={}
            for line in git(repo,"ls-tree","-z",tree_id).split(b"\0"):
                if not line:continue
                desc,base=line.decode().split("\t",1)
                path=folder+"/"+base
                if possible_path(path):relevant[path]=desc.split()[2]
            TREE_CACHE[key]=relevant
        found.update(TREE_CACHE[key])
    return found

def refs(repo, prefix):
    raw=git(repo,"for-each-ref","--format=%(refname) %(objectname)",prefix).decode()
    return dict(line.split() for line in raw.splitlines())

def site():
    data={}
    for service in ("queue","pending"):
        data[service]={}
        for off in range(0,len(PATHS),15):
            batch=PATHS[off:off+15]
            params={"view":"earliest","paths":",".join(batch)}
            if service=="pending":
                params["by"]="tharunekam"
            response=get("https://lefttosolve.com/api/"+service+"?"+urlencode(params))
            if not isinstance(response.get("earliest"),dict):
                raise ValueError("missing live exact priority response")
            data[service].update(response["earliest"])
        put("priority-"+service,data[service])
    for target in TARGETS:
        detail=get("https://lefttosolve.com/api/problems/"+target)
        board=get("https://lefttosolve.com/api/desk/board?"+urlencode({"problem":target,"since":0}))
        put("desk-"+target,{"detail":detail,"board":board})
        print(target, "desk",json.dumps({"status":detail.get("status"),"team":board.get("team")}),flush=True)
    return data

def claims():
    branches=refs("work","refs/remotes/fleet")
    keys={}
    for name,sha in branches.items():
        folder="research/math-fleet/workers/"+name.rsplit("/",1)[-1].split("-")[0]
        rows=tree("work",sha,folder,"research/math-fleet/claims","claims")
        for path,blob in rows.items():
            low=path.lower()
            if low.endswith(".json") and (low.endswith(("/state.json","/claim.json","/claims.json")) or "/claims/" in low):
                keys.setdefault(blob,[]).append((name,path))
    markers={}
    for blob,locations in keys.items():
        body=git("work","cat-file","blob",blob).decode()
        for target in TARGETS:
            if target in body:
                markers.setdefault(target,[]).extend([{"ref":b,"path":p,"blob":blob} for b,p in locations])
    result={"branch_heads":branches,"unique_claim_blobs":len(keys),"matches":markers}
    for branch,path in (("agent-operations","research/agent-operations/CONTROL.json"),("math-fleet-control","research/math-fleet/CONTROL.json")):
        ref="refs/remotes/registry/"+branch
        result[branch]={"head":git("work","rev-parse",ref).decode().strip(),
                        "records":{k:v for k,v in json.loads(git("work","show",ref+":"+path)).get(
                              "tasks" if branch=="agent-operations" else "targets",{}).items() if any(t in k for t in TARGETS)}}
    put("fleet-claims",result)
    print("Worker refs and distinct claim files",len(branches),len(keys),flush=True)

def fork_refs():
    b=refs("submission","refs/remotes/submission")
    cache={}
    hits={}
    for ref,sha in b.items():
        if sha not in cache:
            cache[sha]=related_files("submission",sha)
        if cache[sha]:
            hits[ref]=cache[sha]
    put("fork-refs",{"heads":b,"hits":hits,"unique_tips":len(cache)})
    print("Fork refs",len(b),"candidate and covering paths",sum(map(len,hits.values())),flush=True)

def gql(query,variables):
    answer=get("https://api.github.com/graphql",{"query":query,"variables":variables})
    if answer.get("errors"):
        raise ValueError(str(answer["errors"])[:500])
    return answer["data"]

def pull_graphql(owner, name):
    now=dt.datetime.now(dt.timezone.utc)
    since=(now-dt.timedelta(hours=24)).isoformat().replace("+00:00","Z")
    all_matches=[]; totals={}
    query="""query($owner:String!,$repo:String!,$states:[PullRequestState!],$cursor:String){
      repository(owner:$owner,name:$repo){pullRequests(states:$states,first:15,after:$cursor,
      orderBy:{field:UPDATED_AT,direction:DESC}){pageInfo{hasNextPage endCursor}
      nodes{number url updatedAt mergedAt changedFiles files(first:8){
      totalCount pageInfo{hasNextPage endCursor} nodes{path changeType}}}}}}"""
    more="""query($owner:String!,$repo:String!,$number:Int!,$cursor:String){
      repository(owner:$owner,name:$repo){pullRequest(number:$number){files(first:100,after:$cursor){
      totalCount pageInfo{hasNextPage endCursor} nodes{path changeType}}}}}"""
    for state in ("OPEN","MERGED"):
        cursor=None; checked=0
        while True:
            page=gql(query,{"owner":owner,"repo":name,"states":[state],"cursor":cursor})["repository"]["pullRequests"]
            old=False
            for pr in page["nodes"]:
                if state=="MERGED" and pr["updatedAt"]<since:
                    old=True; break
                if state=="MERGED" and pr["mergedAt"]<since: continue
                group=pr["files"]; files=group["nodes"][:]
                while group["pageInfo"]["hasNextPage"]:
                    group=gql(more,{"owner":owner,"repo":name,"number":pr["number"],
                             "cursor":group["pageInfo"]["endCursor"]})["repository"]["pullRequest"]["files"]
                    files.extend(group["nodes"])
                if len(files)!=pr["changedFiles"]:
                    raise ValueError("Incomplete changed-file listing for "+pr["url"])
                hits=[r for r in files if possible_path(r["path"])]
                if hits: all_matches.append({"pr":pr["url"],"state":state,"files":hits})
                checked+=1
            if old or not page["pageInfo"]["hasNextPage"]:break
            cursor=page["pageInfo"]["endCursor"]
        totals[state]=checked
        put("pulls-"+owner,{"since":since,"counts":totals,"matches":all_matches})
    print("Pull request counts",owner,totals,flush=True)

def possible_path(path):
    if path in PATHS: return True
    if "/" not in path: return False
    folder,name=path.split("/",1)
    if folder not in ("proofs","reductions") or not name.endswith(".lean"): return False
    stem=name[:-5]
    return any(stem==t or stem.startswith(t+".R") for t in TARGETS)

def scan_pull_pages(owner,name):
    api=f"https://api.github.com/repos/{owner}/{name}/pulls"
    since=(dt.datetime.now(dt.timezone.utc)-dt.timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    totals={}; matches=[]
    for state in ("open","closed"):
        page=1; count=0
        while True:
            rows=get(api+"?"+urlencode({"state":state,"per_page":100,"page":page,
                                          "sort":"updated","direction":"desc"}))
            if not isinstance(rows,list): raise ValueError("incomplete pull list")
            finished=False
            for pr in rows:
                if state=="closed" and pr["updated_at"]<since:
                    finished=True; break
                if state=="closed" and (pr["merged_at"] or "")<since: continue
                number=pr["number"]; files=[]; fp=1
                while True:
                    chunk=get(f"{api}/{number}/files?per_page=100&page={fp}")
                    if not isinstance(chunk,list): raise ValueError("incomplete REST file list")
                    files.extend(chunk)
                    if len(chunk)<100: break
                    if len(files)>=3000: raise ValueError("REST changed-file cap for "+pr["html_url"])
                    fp+=1
                hits=[x["filename"] for x in files if possible_path(x["filename"])]
                if hits: matches.append({"pr":pr["html_url"],"state":state,"files":hits})
                count+=1
            totals[state]=count
            put("pulls-rest-"+owner,{"since":since,"counts":totals,"matches":matches,"last_page":page})
            if finished or len(rows)<100:break
            page+=1
    print("REST pull counts",owner,totals,flush=True)

def pull_files(owner,name):
    try:
        return pull_graphql(owner,name)
    except (OSError,ValueError) as exc:
        print("Switching from GraphQL to REST for",owner,str(exc)[:500],flush=True)
        return scan_pull_pages(owner,name)

if __name__=="__main__":
    if not (OUT/"canonical.json").exists():
        put("canonical",{"commit":git("canonical","rev-parse","HEAD").decode().strip(),
                         "files":related_files("canonical","HEAD"),"targets":TARGETS})
    errors={}
    for label,job in (("site",site),("claims",claims),("fork",fork_refs),
                       ("fork-prs",lambda:pull_files("tharunekam","open-math-agents")),
                       ("upstream-prs",lambda:pull_files("lefttosolve2","open-math-agents"))):
        try: job()
        except (ValueError,OSError,subprocess.CalledProcessError) as exc:
            errors[label]=str(exc)[:600]
            print(label,errors[label],flush=True)
    put("completion",{"errors":errors,"all_checks_completed":not errors})
    if errors: raise SystemExit(1)
