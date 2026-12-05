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
from urllib.error import HTTPError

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
                raise
            time.sleep(int(err.headers.get("Retry-After","0")) or 3*(attempt+1))

def tree(repo, ref, *paths):
    rows={}
    for raw in git(repo,"ls-tree","-rz",ref,"--",*paths).split(b"\0"):
        if raw:
            meta,path=raw.decode().split("\t",1)
            rows[path]=meta.split()[2]
    return rows

def refs(repo, prefix):
    raw=git(repo,"for-each-ref","--format=%(refname) %(objectname)",prefix).decode()
    return dict(line.split() for line in raw.splitlines())

def site():
    data={}
    for service in ("queue","pending"):
        data[service]={}
        for off in range(0,len(PATHS),15):
            batch=PATHS[off:off+15]
            response=get("https://lefttosolve.com/api/"+service+"?"+urlencode({"view":"earliest","paths":",".join(batch)}))
            if not isinstance(response.get("earliest"),dict):
                raise ValueError("missing live exact priority response")
            data[service].update(response["earliest"])
        put("priority-"+service,data[service])
    for target in TARGETS:
        detail=get("https://lefttosolve.com/api/problems/"+target)
        board=get("https://lefttosolve.com/api/desk/board?"+urlencode({"problem":target}))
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
            cache[sha]=tree("submission",sha,*PATHS)
        if cache[sha]:
            hits[ref]=cache[sha]
    put("fork-refs",{"heads":b,"hits":hits,"unique_tips":len(cache)})
    print("Fork refs",len(b),"candidate and covering paths",sum(map(len,hits.values())),flush=True)

def gql(query,variables):
    answer=get("https://api.github.com/graphql",{"query":query,"variables":variables})
    if answer.get("errors"):
        raise ValueError(str(answer["errors"])[:500])
    return answer["data"]

def pull_files(owner, name):
    now=dt.datetime.now(dt.timezone.utc)
    since=(now-dt.timedelta(hours=24)).isoformat().replace("+00:00","Z")
    all_matches=[]; totals={}
    query="""query($owner:String!,$repo:String!,$states:[PullRequestState!],$cursor:String){
      repository(owner:$owner,name:$repo){pullRequests(states:$states,first:75,after:$cursor,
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
                hits=[r for r in files if r["path"] in PATHS]
                if hits: all_matches.append({"pr":pr["url"],"state":state,"files":hits})
                checked+=1
            if old or not page["pageInfo"]["hasNextPage"]:break
            cursor=page["pageInfo"]["endCursor"]
        totals[state]=checked
        put("pulls-"+owner,{"since":since,"counts":totals,"matches":all_matches})
    print("Pull request counts",owner,totals,flush=True)

if __name__=="__main__":
    if not (OUT/"canonical.json").exists():
        put("canonical",{"commit":git("canonical","rev-parse","HEAD").decode().strip(),
                         "files":tree("canonical","HEAD",*PATHS),"targets":TARGETS})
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
