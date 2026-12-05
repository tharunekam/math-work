"""Read the actual changed paths of every open PR and the last 48 hours of merges."""
import datetime as dt
import gzip
import json
from pathlib import Path
import subprocess
import sys
import time
from census import ANCESTORS, CANDIDATES, interesting

FIELDS = """number state url title headRefOid createdAt updatedAt mergedAt changedFiles
  author { login }
  files(first:100) { nodes { path } pageInfo { hasNextPage endCursor } }"""
PAGES = """query($owner:String!,$name:String!,$state:PullRequestState!,$order:PullRequestOrderField!,
  $direction:OrderDirection!,$after:String,$size:Int!) {
  rateLimit { remaining cost resetAt }
  repository(owner:$owner,name:$name) {
    pullRequests(first:$size,after:$after,states:[$state],orderBy:{field:$order,direction:$direction}) {
      totalCount pageInfo { hasNextPage endCursor } nodes { """+FIELDS+""" }
    }
  }
}"""
MORE = """query($owner:String!,$name:String!,$number:Int!,$after:String!) {
  rateLimit { remaining cost resetAt }
  repository(owner:$owner,name:$name) { pullRequest(number:$number) {
    headRefOid files(first:100,after:$after) { nodes { path } pageInfo { hasNextPage endCursor } }
  }}
}"""

def now():
    return dt.datetime.now(dt.UTC)

def timestamp(s):
    return dt.datetime.fromisoformat(s.replace("Z","+00:00"))

def query(text, variables):
    payload=json.dumps({"query":text,"variables":variables}).encode()
    for delay in [0,3,15,45,90]:
        if delay:
            time.sleep(delay)
        p=subprocess.run(["gh","api","graphql","--input","-"],input=payload,capture_output=True,timeout=120)
        if p.returncode==0:
            content=json.loads(p.stdout)
            if not content.get("errors") and content.get("data",{}).get("repository") is not None:
                data=content["data"]
                rate=data["rateLimit"]
                if rate["remaining"]<max(8,rate["cost"]+2):
                    seconds=max(1,(timestamp(rate["resetAt"])-now()).total_seconds()+3)
                    print("Respecting GitHub quota reset at",rate["resetAt"],flush=True)
                    while seconds>0:
                        part=min(60,seconds)
                        time.sleep(part)
                        seconds-=part
                return data["repository"]
        last=(p.stderr.decode(errors="replace")+" "+p.stdout.decode(errors="replace"))[:360]
    raise RuntimeError("GitHub pull request query failed: "+last)

def match(path):
    bits=path.split("/")
    if len(bits)!=2 or bits[0] not in {"proofs","reductions"} or not bits[1].endswith(".lean"):
        return False
    key=bits[1][:-5]
    if interesting(key):
        return True
    if bits[0]=="reductions":
        prefix,sep,number=key.rpartition(".R")
        return bool(sep and number.isdigit() and prefix in ANCESTORS)
    return False

def scan(owner,repo,state,order,direction,cutoff,report,stage):
    after=None
    size=80
    count=0
    paths=0
    while True:
        result=query(PAGES,{"owner":owner,"name":repo,"state":state,"order":order,
                            "direction":direction,"after":after,"size":size})["pullRequests"]
        report["total_at_first_page"].setdefault(stage,result["totalCount"])
        done=False
        for p in result["nodes"]:
            if cutoff is not None and timestamp(p["updatedAt"])<cutoff:
                done=True
                break
            if state=="MERGED" and cutoff is not None and timestamp(p["mergedAt"])<cutoff:
                continue
            f=p["files"]
            got=[x["path"] for x in f["nodes"]]
            page=f["pageInfo"]
            while page["hasNextPage"]:
                item=query(MORE,{"owner":owner,"name":repo,"number":p["number"],"after":page["endCursor"]})["pullRequest"]
                if item["headRefOid"]!=p["headRefOid"]:
                    raise ValueError("head moved mid-file pagination for PR "+str(p["number"]))
                f=item["files"]
                got.extend(x["path"] for x in f["nodes"])
                page=f["pageInfo"]
            if len(got)!=p["changedFiles"] or len(set(got))!=len(got):
                raise ValueError("incomplete file list for PR "+str(p["number"]))
            count+=1
            paths+=len(got)
            hits=[x for x in got if match(x)]
            if hits:
                report["matches"][owner+"/"+repo+"#"+str(p["number"])]={
                    **{k:v for k,v in p.items() if k!="files"},"paths":hits}
        report["progress"][stage]={"prs":count,"files":paths,"last_cursor":after,"complete":False}
        if count%800<80:
            print(stage,count,"PRs",paths,"changed paths",flush=True)
        if done or not result["pageInfo"]["hasNextPage"]:
            break
        after=result["pageInfo"]["endCursor"]
    report["progress"][stage]["complete"]=True

if __name__=="__main__":
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    began=now()
    report={"began":began.isoformat(),"candidates":CANDIDATES,"total_at_first_page":{},"progress":{},"matches":{}}
    try:
        for owner in ["tharunekam","lefttosolve2"]:
            repo="open-math-agents"
            scan(owner,repo,"OPEN","CREATED_AT","ASC",None,report,owner+"-all-open")
            scan(owner,repo,"MERGED","UPDATED_AT","DESC",began-dt.timedelta(hours=48),report,owner+"-recent-merges")
            scan(owner,repo,"OPEN","UPDATED_AT","DESC",began-dt.timedelta(minutes=2),report,owner+"-open-updates")
        report["complete"]=True
    finally:
        report["ended_at"]=now().isoformat()
        (out/"pull-requests.json.gz").write_bytes(gzip.compress(json.dumps(report).encode(),mtime=0))
