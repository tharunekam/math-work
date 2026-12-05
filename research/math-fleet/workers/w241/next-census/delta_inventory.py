"""Reconcile a verified all-PR head census with complete all-state updated intervals."""
from datetime import datetime,timedelta,timezone
from hashlib import sha256
from pathlib import Path
import gzip,json,os,re,subprocess,time

BASE=Path("baseline");ROOT=Path("filings");STATE=ROOT/"state.json.gz"
OWNERS=("tharunekam","lefttosolve2")
BASE_BEGIN="2026-12-05T06:13:17Z"
def now():return datetime.now(timezone.utc)
def fmt(t):return t.strftime("%Y-%m-%dT%H:%M:%SZ")
def parse(s):return datetime.fromisoformat(s.replace("Z","+00:00"))
def save(s):
    ROOT.mkdir(exist_ok=True);tmp=STATE.with_suffix(".tmp")
    tmp.write_bytes(gzip.compress(json.dumps(s,separators=(",",":")).encode(),compresslevel=3,mtime=0));tmp.replace(STATE)
def initial():
    records={o:{} for o in OWNERS};data=(BASE/"prs.jsonl").read_bytes();summary=(BASE/"summary.json").read_bytes()
    assert sha256(data).hexdigest()=="9425c8156729e49abadc90edfb983ba395ccc08272c8a0b7e68db72e70afa4bd"
    assert sha256(summary).hexdigest()=="bcb39742bdb4acd5438b292e1041f8dd2f1138854b5195031555ebe9c3a954c0"
    src=json.loads(summary)
    assert all(src["scans"][k]["complete"] for k in ("tharunekam/OPEN","lefttosolve2/OPEN","lefttosolve2/MERGED","lefttosolve2/OPEN/delta","lefttosolve2/MERGED/delta"))
    for line in data.splitlines():
        lab,num,oid,title,_=json.loads(line);owner,status,*_=lab.split("/")
        if not re.fullmatch(r"[0-9a-f]{40}",oid):raise ValueError("invalid archived head")
        records[owner][str(num)]=[status,oid,title,None,None,None]
    if sum(map(len,records.values()))!=59345:raise ValueError("archived global population differs")
    return {"init":fmt(now()),"baseline_commit":"b773f537bab81e42015399d19a4eac5b166e033b",
            "archive":15919623928,"baseline_merged_since":src["since"],"stage":0,"pages":0,"scopes":{},"records":records}
def query(owner,lo,hi,page):
    expr=f"repo:{owner}/open-math-agents is:pr updated:{lo}..{hi}"
    args=["gh","api","--method","GET","search/issues","-f","q="+expr,"-f","per_page=100","-f","page="+str(page),
          "-f","sort=updated","-f","order=asc","--jq",
          "{total_count,incomplete_results,items:[.items[]|{number,node_id,title,state,updated_at,merged_at:.pull_request.merged_at}]}"]
    p=subprocess.run(args,capture_output=True,timeout=60)
    if p.returncode:raise TimeoutError(p.stderr.decode(errors="replace")[:170])
    data=json.loads(p.stdout)
    if data["incomplete_results"]:raise TimeoutError("incomplete provider search")
    return data
def fresh_heads(s):
    report={}
    for owner in OWNERS:
        records=s["records"][owner]
        if records:
            url="https://github.com/"+owner+"/open-math-agents.git"
            raw=subprocess.check_output(["git","-c","protocol.version=2","ls-remote","--refs",url,"refs/pull/*/head"],timeout=170)
            heads={}
            for oid,ref in (line.split() for line in raw.decode().splitlines()):
                match=re.fullmatch(r"refs/pull/([0-9]+)/head",ref)
                if not match or not re.fullmatch(r"[0-9a-f]{40}",oid) or match[1] in heads:raise ValueError("invalid PR Git ref")
                heads[match[1]]=oid
            missing=[];untracked_changes=[]
            for n,row in records.items():
                if row[0]=="CLOSED":continue
                if n not in heads:missing.append(n);continue
                if row[1] and row[1]!=heads[n] and row[3] is None:untracked_changes.append(n)
                row[1]=heads[n]
            report[owner]={"all_pr_refs":len(heads),"refs_sha256":sha256(raw).hexdigest(),"missing_reported_refs":missing,
                           "changed_since_baseline_without_recorded_update":untracked_changes}
        else:report[owner]={"all_pr_refs_examined":0,"missing_reported_refs":[],"changed_since_baseline_without_recorded_update":[]}
        q=f"repo:{owner}/open-math-agents is:pr is:open"
        out=subprocess.run(["gh","api","--method","GET","search/issues","-f","q="+q,"-f","per_page=1","--jq","{total_count,incomplete_results}"],capture_output=True,timeout=40)
        if out.returncode:raise TimeoutError(out.stderr.decode(errors="replace")[:160])
        observed=json.loads(out.stdout);assert observed["incomplete_results"] is False
        report[owner]["provider_open_count"]=observed["total_count"]
        report[owner]["inventory_open_count"]=sum(row[0]=="OPEN" for row in records.values())
        report[owner]["observed"]=fmt(now())
    s["git_heads"]=report
    s["full_coverage"]=all(not v["missing_reported_refs"] and not v["changed_since_baseline_without_recorded_update"]
                            and v["provider_open_count"]==v["inventory_open_count"] for v in report.values())

def main():
    s=json.loads(gzip.decompress(STATE.read_bytes())) if STATE.exists() else initial()
    before=s["pages"];deadline=time.monotonic()+570;why=None
    try:
        while s["stage"]<4 and time.monotonic()+25<deadline:
            owner=OWNERS[s["stage"]%2];phase=s["stage"]//2;scope=str(phase)+":"+owner
            if scope not in s["scopes"]:
                lo=BASE_BEGIN if phase==0 else fmt(parse(s["init"])-timedelta(minutes=2))
                hi=s["init"] if phase==0 else s.setdefault("final_cutoff",fmt(now()))
                s["scopes"][scope]={"from":lo,"through":hi,"todo":[[lo,hi]],"complete_windows":[]}
            cfg=s["scopes"][scope];low,high=cfg["todo"][-1];w=cfg.setdefault("current",{"page":1,"ids":[]})
            data=query(owner,low,high,w["page"]);total=data["total_count"];s["pages"]+=1
            def split():
                a,b=parse(low),parse(high)
                if a>=b:raise ValueError("one-second interval exceeds searchable limit")
                mid=a+timedelta(seconds=int((b-a).total_seconds())//2)
                cfg["todo"].pop();cfg["todo"].extend([(fmt(mid+timedelta(seconds=1)),high),(low,fmt(mid))]);cfg.pop("current",None)
            if total>800:split()
            else:
                ids=set(w["ids"])
                for v in data["items"]:
                    if not low<=v["updated_at"]<=high:
                        # The search index may have matched an older timestamp while the returned
                        # object already contains its later state. Keep the real ID and refresh it.
                        cfg.setdefault("timestamp_drift",{})[str(v["number"])]=[low,high,v["updated_at"]]

                    n=str(v["number"]);old=s["records"][owner].get(n)
                    if old and old[4] and old[4]!=v["node_id"]:raise ValueError("PR identity changed")
                    status="MERGED" if v["merged_at"] else v["state"].upper()
                    if not old or old[3] is None or old[3]<=v["updated_at"]:
                        s["records"][owner][n]=[status,old[1] if old else None,v["title"],v["updated_at"],v["node_id"],v["merged_at"]]
                    ids.add(v["number"])
                w["ids"]=sorted(ids)
                if len(ids)==total and w["page"]>=max(1,(total+99)//100):
                    cfg["complete_windows"].append([low,high,total,sha256(("".join(str(i)+"\n" for i in sorted(ids))).encode()).hexdigest()])
                    cfg["todo"].pop();cfg.pop("current",None)
                    if not cfg["todo"]:cfg["completed"]=fmt(now());s["stage"]+=1
                elif len(data["items"])<100 or w["page"]>=8:split()
                else:w["page"]+=1
            if s["pages"]%5==0 or not cfg["todo"]:
                save(s);print(scope,"pages",s["pages"],"windows",len(cfg["complete_windows"]),"remaining",len(cfg["todo"]),flush=True)
            time.sleep(4)
        if s["stage"]==4 and not s.get("git_heads") and time.monotonic()+200<deadline:
            fresh_heads(s)
    except (TimeoutError,subprocess.TimeoutExpired) as e:why=str(e)[:200]
    finally:
        s["complete"]=s["stage"]==4 and bool(s.get("git_heads"));s["pause_reason"]=why;s["last_pass"]=fmt(now());save(s)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"],"a") as f:
                print("complete="+str(s["complete"]).lower(),file=f);print("progress="+str(s["pages"]>before or (s["stage"]==4 and not s["complete"])).lower(),file=f)
        print("stage",s["stage"],"unique",sum(map(len,s["records"].values())),"reason",why,flush=True)
if __name__=="__main__":main()
