"""Read actual PR objects to reconcile gaps between search results and public Git refs."""
from datetime import timedelta
from pathlib import Path
import gzip,json,os,re,subprocess,time
from delta_inventory import OWNERS,STATE,fmt,now,parse,save

FIELDS="number id title state headRefOid mergedAt updatedAt"
FLOOR="2026-12-05T05:50:00Z"

def gql(query,**params):
    cmd=["gh","api","graphql","-f","query="+query]
    for name,v in params.items():
        if v is not None:cmd.extend(["-f",name+"="+str(v)])
    r=subprocess.run(cmd,capture_output=True,timeout=70)
    if r.returncode:raise RuntimeError(r.stderr.decode(errors="replace")[:300])
    body=json.loads(r.stdout)
    if body.get("errors"):raise RuntimeError(str(body["errors"])[:400])
    return body["data"]["repository"]

def record(s,owner,v):
    n=str(v["number"]);old=s["records"][owner].get(n)
    if not n.isdigit() or not re.fullmatch(r"[0-9a-f]{40}",v["headRefOid"]):raise ValueError("invalid direct GitHub identity")
    if old and old[4] is not None and old[4]!=v["id"]:raise ValueError("different GitHub node")
    if not old or not old[3] or old[3]<=v["updatedAt"]:
        s["records"][owner][n]=[v["state"],v["headRefOid"],v["title"],v["updatedAt"],v["id"],v["mergedAt"]]

def updated(s,o,k,cut):
    w=s["direct_walks"].setdefault(str(k)+":"+o,{"cursor":None,"count":0,"pages":0,"from":cut})
    q='query($owner:String!,$cursor:String){repository(owner:$owner,name:"open-math-agents"){pullRequests(first:100,after:$cursor,orderBy:{field:UPDATED_AT,direction:DESC}){nodes{'+FIELDS+'}pageInfo{hasNextPage endCursor}}}}'
    r=gql(q,owner=o,cursor=w["cursor"])["pullRequests"]
    dates=[x["updatedAt"] for x in r["nodes"]]
    if dates!=sorted(dates,reverse=True):
        samples=w.setdefault("concurrent_timestamp_samples",[])
        if len(samples)<8:samples.append({"page":w["pages"]+1,"newest":max(dates),"oldest":min(dates)})
    w["entire_pages_before_cutoff"]=w.get("entire_pages_before_cutoff",0)+1 if dates and max(dates)<cut else 0
    for row in r["nodes"]:
        if row["updatedAt"]>=cut:record(s,o,row);w["count"]+=1
    w["pages"]+=1
    if not r["pageInfo"]["hasNextPage"] or w["entire_pages_before_cutoff"]>=3:
        w["finished"]=fmt(now());return True
    nxt=r["pageInfo"]["endCursor"]
    if not nxt or nxt==w["cursor"]:raise ValueError("cursor did not advance")
    w["cursor"]=nxt;return False

def exact(s,o):
    queue=s["direct_todo"][o];batch=queue[:25]
    if not batch:return True
    aliases=" ".join("n"+n+":pullRequest(number:"+n+"){"+FIELDS+"}" for n in batch)
    q='query($owner:String!){repository(owner:$owner,name:"open-math-agents"){'+aliases+'}}'
    res=gql(q,owner=o)
    for n in batch:
        x=res["n"+n]
        if x is None or str(x["number"])!=n:raise ValueError("inaccessible direct pull request "+n)
        record(s,o,x)
    del queue[:len(batch)]
    return not queue

def population(s):
    q='query($owner:String!){repository(owner:$owner,name:"open-math-agents"){pullRequests(states:OPEN,first:1){totalCount}}}'
    out={}
    for o in OWNERS:
        data=s["records"][o];expected=gql(q,owner=o)["pullRequests"]["totalCount"]
        out[o]={"provider_open":expected,"inventoried_open":sum(r[0]=="OPEN" for r in data.values()),
          "missing_oids":[n for n,row in data.items() if row[0] in {"OPEN","MERGED"} and not row[1]],"read":fmt(now())}
    s["direct_population"]=out
    s["direct_full_coverage"]=all(r["provider_open"]==r["inventoried_open"] and not r["missing_oids"] for r in out.values())

def main():
    s=json.loads(gzip.decompress(STATE.read_bytes()))
    if "direct_stage" not in s:
        if not s["complete"] or s["baseline_commit"]!="b773f537bab81e42015399d19a4eac5b166e033b":raise ValueError("wrong seed")
        todo={o:sorted(set(s["git_heads"][o]["missing_reported_refs"])|set(s["git_heads"][o]["changed_since_baseline_without_recorded_update"]),key=int) for o in OWNERS}
        s.update(direct_stage=0,direct_walks={},direct_todo=todo,direct_ops=0,direct_begin=fmt(now()),direct_seed=15943417000)
    last=s["direct_ops"];deadline=time.monotonic()+520;why=None
    try:
        while s["direct_stage"]<7 and time.monotonic()<deadline:
            k=s["direct_stage"];o=OWNERS[k%2]
            if k<2:done=updated(s,o,k,FLOOR)
            elif k<4:done=exact(s,o)
            elif k<6:done=updated(s,o,k,fmt(parse(s["direct_begin"])-timedelta(minutes=2)))
            else:population(s);done=True
            if done:s["direct_stage"]+=1
            s["direct_ops"]+=1
            if done or s["direct_ops"]%10==0:
                save(s);print("DIRECT",s["direct_stage"],s["direct_ops"],"remaining",sum(map(len,s["direct_todo"].values())),flush=True)
            time.sleep(0.4)
    except (RuntimeError,subprocess.TimeoutExpired) as e:why=str(e)
    finally:
        s["direct_error"]=why;s["direct_checked"]=fmt(now());save(s)
        with open(os.environ["GITHUB_OUTPUT"],"a") as f:
            print("complete="+str(s["direct_stage"]==7).lower(),file=f)
            print("progress="+str(s["direct_ops"]>last).lower(),file=f)
        print("DIRECT RESULT",s["direct_stage"],s.get("direct_full_coverage"),s.get("direct_population"),why,flush=True)
if __name__=="__main__":main()
