"""Inventory actual GitHub PR identities independently of per-PR file collection."""
from datetime import datetime, timedelta, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

OWNERS = ("tharunekam", "lefttosolve2")
SCOPES = [(owner, phase) for owner in OWNERS for phase in ("open", "merged", "updated")]
ROOT = Path("filings")
OUT = ROOT / "state.json.gz"
SAMPLE = re.compile(r"erd[oöő]s[ ._-]*1052|erdos1052|\b590550\b",re.I)
CANDIDATE = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"

def clock():
    return datetime.now(timezone.utc)

def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")

def save(state):
    ROOT.mkdir(exist_ok=True)
    temp=OUT.with_suffix(".new")
    temp.write_bytes(gzip.compress(json.dumps(state,separators=(",",":")).encode(),compresslevel=4,mtime=0))
    temp.replace(OUT)

def search(owner, phase, since, until, page, start, delta_end):
    query=f"repo:{owner}/open-math-agents is:pr created:{since}..{until}"
    if phase=="open":query+=" is:open"
    elif phase=="merged":query+=f" is:merged merged:{iso(start-timedelta(hours=48))}..{iso(start)}"
    else:query+=f" updated:{iso(start-timedelta(minutes=2))}..{delta_end}"
    fields="{total_count,incomplete_results,items:[.items[]|{number,node_id,title,body,created_at,updated_at,closed_at,state,merged_at:.pull_request.merged_at,author:.user.login}]}"
    cmd=["gh","api","--method","GET","search/issues","-f","q="+query,"-f","sort=created","-f","order=asc",
         "-f","per_page=100","-f","page="+str(page),"--jq",fields]
    res=subprocess.run(cmd,capture_output=True,timeout=70)
    if res.returncode:
        raise TimeoutError("GitHub search "+res.stderr.decode(errors="replace")[:215])
    raw=json.loads(res.stdout)
    if raw["incomplete_results"] is not False:raise TimeoutError("GitHub flagged an incomplete search")
    return raw

def compact(row):
    title,body=row['title'] or '',row['body'] or ''
    text=title+"\n"+body
    related=SAMPLE.search(text) is not None
    # Keep the explicit title and the exact registered paths named in the PR.
    # Paths below are text indicators. Authoritative file paths are checked separately.
    mentions=sorted(set(re.findall(r"Erdos1052\.erdos_1052(?:\.(?:H|R)\d+)*",text,re.I))) if related else []
    return [row["node_id"],row["created_at"],row["updated_at"],row["state"],row["closed_at"],row["merged_at"],
            row["author"],title,related,mentions]

def main():
    start_state={"schema":1,"began":iso(clock()),"stage":0,"pages":0,"scopes":{},"records":{o:{} for o in OWNERS}}
    st=json.loads(gzip.decompress(OUT.read_bytes())) if OUT.exists() else start_state
    began=datetime.fromisoformat(st["began"].replace("Z","+00:00")); initial=st["pages"]
    limit=time.monotonic()+590; stop=None
    try:
        while st["stage"]<len(SCOPES) and time.monotonic()+35<limit:
            owner,phase=SCOPES[st["stage"]];key=owner+"-"+phase
            cur=st["scopes"].setdefault(key,{"pages":0,"rows":0,"since":"2008-01-01T00:00:00Z",
                 "ceiling":iso(began) if phase!="updated" else iso(clock()),"tie":1,"lead":[]})
            if "windows" not in cur:
                # A paginated, small date range is checked by its entire ID set. This does not
                # depend on GitHub returning a page in monotone creation-time order.
                low=datetime.fromisoformat("2008-01-01T00:00:00+00:00")
                high=datetime.fromisoformat(cur["ceiling"].replace("Z","+00:00"))
                recent=high-timedelta(days=28)
                cur["windows"]=[[iso(recent),iso(high)],[iso(low),iso(recent-timedelta(seconds=1))]]
                cur["window_proofs"]=[]
            low,high=cur["windows"][-1]
            pending=cur.setdefault("current_window",{"page":1,"numbers":[]})
            data=search(owner,phase,low,high,pending["page"],began,cur["ceiling"])
            total=data["total_count"]
            cur.setdefault("observed_initial_total",total)
            left=datetime.fromisoformat(low.replace("Z","+00:00"))
            right=datetime.fromisoformat(high.replace("Z","+00:00"))
            def split():
                if right<=left:raise ValueError("more than 1000 distinct PRs in a single creation second")
                middle=left+timedelta(seconds=int((right-left).total_seconds())//2)
                cur["windows"].pop()
                cur["windows"].extend([[iso(middle+timedelta(seconds=1)),high],[low,iso(middle)]])
                cur.pop("current_window",None)
            cur["pages"]+=1;st["pages"]+=1
            if total>800:
                split()
            else:
                ids=set(pending["numbers"])
                for row in data["items"]:
                    if not low<=row["created_at"]<=high:raise ValueError("outside requested closed date interval")
                    n=str(row["number"]);record=compact(row);old=st["records"][owner].get(n)
                    if old and old[0]!=record[0]:raise ValueError("GitHub PR node identity changed")
                    # A follow-up query can overlap an older stage. Keep the freshest actual state.
                    if old is None or record[2]>=old[2]:st["records"][owner][n]=record
                    ids.add(row["number"])
                pending["numbers"]=sorted(ids)
                if len(ids)==total and (len(data["items"])<100 or pending["page"]>=max(1,(total+99)//100)):
                    cur["window_proofs"].append({"from":low,"through":high,"count":total,"checked_at":iso(clock()),
                       "pr_number_sha256":hashlib.sha256(("".join(str(n)+"\n" for n in sorted(ids))).encode()).hexdigest()})
                    cur["windows"].pop()
                    cur.pop("current_window",None)
                    cur["rows"]=sum(v["count"] for v in cur["window_proofs"])
                    if not cur["windows"]:
                        cur["completed_at"]=iso(clock());st["stage"]+=1
                elif len(data["items"])<100 or pending["page"]>=8:
                    if right==left:raise TimeoutError("mutable one-second search range; recheck at the next pass")
                    split()
                else:pending["page"]+=1
            save(st)
            if st["pages"]%5==0 or not cur["windows"]:
                print(key,cur["pages"],cur["rows"],"window",low,high,flush=True)
            time.sleep(4)
    except (TimeoutError,subprocess.TimeoutExpired) as exc:stop=str(exc)[:270]
    finally:
        st["last_pass"]=iso(clock());st["pause_reason"]=stop;st["complete"]=st["stage"]==len(SCOPES);save(st)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"],"a") as f:
                print("complete="+str(st["complete"]).lower(),file=f)
                print("progress="+str(st["pages"]>initial).lower(),file=f)
        print("stage",st["stage"],"pages",st["pages"],"pause",stop,flush=True)
if __name__=="__main__":main()
