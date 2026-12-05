"""Inspect explicit main history for both Erdős 687(iii) proof paths and the previously merged direct reductions."""
from datetime import datetime,timezone
from pathlib import Path
import json,os,re,subprocess,time

REPO="lefttosolve2/open-math-agents"
TIP="https://github.com/"+REPO+".git"
SINCE="2026-12-03T00:00:00Z"
T="Erdos687.erdos_687.parts.iii";A="Erdos687.erdos_687"
PATHS=["proofs/"+T+".lean","proofs/"+A+".lean",*["reductions/"+T+".R"+str(i)+".lean" for i in range(1,6)]]
root=Path("result");root.mkdir(exist_ok=True)
def now(): return datetime.now(timezone.utc).isoformat()
def save(x): (root/"canonical-e687.json").write_text(json.dumps(x,indent=2)+"\n")
def direct(query,**variables):
    cmd=["gh","api","graphql","-f","query="+query]
    for n,v in variables.items():
        if v is not None:cmd.extend(["-f",n+"="+v])
    res=subprocess.run(cmd,capture_output=True,timeout=90)
    if res.returncode:raise RuntimeError(res.stderr.decode(errors="replace")[:650])
    body=json.loads(res.stdout)
    if body.get("errors"):raise RuntimeError(str(body["errors"])[:650])
    return body["data"]["repository"]
tip=subprocess.check_output(["git","ls-remote",TIP,"refs/heads/main"],timeout=30).decode().split()[0]
if not re.fullmatch(r"[0-9a-f]{40}",tip):raise ValueError("invalid canonical head")
state={"repository":REPO,"commit":tip,"since":SINCE,"started":now(),"paths":{},"complete":False}
for path in PATHS:
    q='query($tip:GitObjectID!,$expr:String!,$path:String!,$since:GitTimestamp!,$after:String){repository(owner:"lefttosolve2",name:"open-math-agents"){current:object(expression:$expr){oid ... on Blob{byteSize}} commit:object(oid:$tip){... on Commit{oid history(first:100,after:$after,path:$path,since:$since){nodes{oid committedDate messageHeadline}pageInfo{hasNextPage endCursor}}}}}}'
    row=state["paths"][path]={"commits":[],"complete":False};after=None;seen=set()
    try:
        while True:
            data=direct(q,tip=tip,expr=tip+":"+path,path=path,since=SINCE,after=after)
            if data["commit"]["oid"]!=tip:raise ValueError("canonical head drifted")
            present=data["current"]
            if present and not re.fullmatch(r"[0-9a-f]{40}",present["oid"]):raise ValueError("invalid canonical blob")
            row["on_main"]=present
            hist=data["commit"]["history"]
            for v in hist["nodes"]:
                if v["oid"] in seen or not re.fullmatch(r"[0-9a-f]{40}",v["oid"]):raise ValueError("invalid history identity")
                seen.add(v["oid"]);row["commits"].append(v)
            if not hist["pageInfo"]["hasNextPage"]:
                row["complete"]=True;break
            nxt=hist["pageInfo"]["endCursor"]
            if not nxt or nxt==after:raise ValueError("nonadvancing historical cursor")
            after=nxt
        print("PATH",path,"current",row["on_main"],"history",len(seen),flush=True)
    except (RuntimeError,subprocess.TimeoutExpired) as exc:
        row["diagnostic"]=str(exc)
        print("HISTORY BACKEND",path,str(exc)[:650],flush=True)
        if "rate limit" in str(exc).lower():break
    finally:save(state)
    time.sleep(2)
state["finished"]=now();state["complete"]=all(state["paths"].get(p,{}).get("complete") for p in PATHS)
save(state)
print("AUTHORITATIVE E687 HISTORY",tip,state["complete"],flush=True)
