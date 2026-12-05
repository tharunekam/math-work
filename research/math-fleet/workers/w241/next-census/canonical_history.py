"""Audit canonical path history and the current importer from the same main commit."""
from datetime import datetime, timezone, timedelta
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode, quote
from urllib.request import Request, urlopen
import json, os, re, time

REPO = "https://api.github.com/repos/lefttosolve2/open-math-agents"
TARGET = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
IMPORTER = "reductions/" + TARGET.rsplit(".H",1)[0] + ".lean"
EXPECTED_IMPORTER = "bd7372a47655ec889d6718a5e4da5d66dc341ad2"
ROOT = Path("history")
OUT = ROOT / "exact-paths.json"

def now():
    return datetime.now(timezone.utc)

def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")

def get(route):
    req = Request(REPO + route, headers={
        "Authorization":"Bearer " + os.environ["GH_TOKEN"],
        "Accept":"application/vnd.github+json",
        "User-Agent":"math-fleet-canonical-path-history",
        "X-GitHub-Api-Version":"2022-11-28",
    })
    for attempt in range(2):
        try:
            with urlopen(req,timeout=38) as r:
                return r.status, json.load(r), r.headers.get("Link","")
        except HTTPError as err:
            body=err.read(1000).decode(errors="replace")
            if err.code==404:return 404,None,""
            if err.code==429 or (err.code==403 and "rate" in body.lower()):
                reset=err.headers.get("X-RateLimit-Reset","")
                after=err.headers.get("Retry-After","")
                pause=max(int(after) if after.isdigit() else 0,
                          int(reset)-int(time.time())+2 if reset.isdigit() else 0)
                if attempt==0 and 1<=pause<=330:
                    print(f"Server paused history reads for {pause} seconds",flush=True)
                    time.sleep(pause)
                    continue
                raise TimeoutError(f"API HTTP {err.code}, retry-after={after}, reset={reset}")
            if err.code not in (502,503,504) or attempt:raise RuntimeError(f"API HTTP {err.code}: "+body[:180])
        except (URLError,TimeoutError) as exc:
            if attempt:raise
        time.sleep(8)

def keep(data):
    ROOT.mkdir(exist_ok=True)
    temp=OUT.with_suffix(".new")
    temp.write_text(json.dumps(data,indent=2)+"\n")
    temp.replace(OUT)

def main():
    run=now()
    code,head,_=get("/git/ref/heads/main")
    if code!=200:raise ValueError("cannot read upstream main")
    head=head["object"]["sha"]
    if not re.fullmatch(r"[0-9a-f]{40}",head):raise ValueError("invalid Git head")
    parts=TARGET.split(".")
    ancestors=[".".join(parts[:i+1]) for i in range(1,len(parts)) if i==1 or parts[i].startswith("H")]
    paths=["proofs/"+n+".lean" for n in ancestors]+[IMPORTER]
    data={"repository":REPO,"head":head,"since":iso(run-timedelta(hours=50)),"until":iso(run),
          "target":TARGET,"paths":{},"complete":False}
    for path in [IMPORTER]+paths[:-1][::-1]:
        row={};data["paths"][path]=row
        try:
            code,info,_=get("/contents/"+quote(path,safe="/")+"?"+urlencode({"ref":head}))
            if code==200:
                if info["path"]!=path or not re.fullmatch(r"[0-9a-f]{40}",info["sha"]):
                    raise ValueError("invalid canonical file record")
                row["current_blob"]=info["sha"]
            elif code==404:row["current_blob"]=None
            else:raise ValueError("incomplete canonical file lookup")
            if path==IMPORTER and row["current_blob"]!=EXPECTED_IMPORTER:
                raise ValueError("canonical importer changed")
            rows=[]
            for page in range(1,101):
                query={"sha":head,"path":path,"since":data["since"],"until":data["until"],"per_page":100,"page":page}
                code,events,link=get("/commits?"+urlencode(query))
                if code!=200 or not isinstance(events,list):raise ValueError("canonical file history unavailable")
                for e in events:
                    if not re.fullmatch(r"[0-9a-f]{40}",e["sha"]):raise ValueError("invalid historical commit")
                    rows.append({"sha":e["sha"],"date":e["commit"]["committer"]["date"],"subject":e["commit"]["message"].splitlines()[0]})
                if 'rel="next"' not in link:break
            else:raise ValueError("incomplete path history")
            row.update(history=rows,complete=True)
        except (TimeoutError,RuntimeError,ValueError,URLError) as exc:
            row["error"]=str(exc)[:260];keep(data)
            if "retry-after=" in str(exc):break
        keep(data)
    data.update(complete=(set(data["paths"])==set(paths) and all(v.get("complete") is True for v in data["paths"].values())),
                finished=iso(now()))
    keep(data)
    print("canonical",head,"verified paths",sum(v.get("complete") is True for v in data["paths"].values()),"/",len(paths))
    if not data["complete"]:raise SystemExit(1)

if __name__=="__main__":main()
