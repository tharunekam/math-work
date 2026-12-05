"""A resumable ID/head census, independent of the Lean-file checker.

GH_TOKEN=... python3 -I pr_census_fast.py --until YYYY-MM-DDTHH:MM:SSZ --state census-dir
A completed heads.tsv is a conservative input to a Git path scanner, not a path-verification receipt.
--max-requests 1 is a small canary: incomplete windows and all rate/cost observations are saved.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import sqlite3
import sys
import threading
import time
from urllib import error, request

REPO="lefttosolve2/open-math-agents"
CREATED="2026-11-25T00:00:00Z"   # earlier than repository creation on this day
OID=re.compile(r"[0-9a-f]{40}")
VERSION="sliced-pr-heads-v1"


def iso(ts):
    return datetime.fromtimestamp(ts,timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def epoch(text):
    return int(datetime.fromisoformat(text.replace("Z","+00:00")).timestamp())


class Retry(Exception):
    pass


class Budget(Exception):
    pass


class GitHub:
    """All concurrent requests share one token, pacer, primary budget and secondary backoff."""
    def __init__(self,rate,deadline):
        self.lock=threading.Lock()
        self.interval=60/rate
        self.next=0.
        self.deadline=deadline
        self.requests=0
        self.cost=0
        self.last_response={}
        self.token=os.environ.get("GH_TOKEN")
        if not self.token:
            raise ValueError("GH_TOKEN is required for the GraphQL census")

    def wait_turn(self):
        while True:
            with self.lock:
                now=time.monotonic()
                delay=max(0,self.next-now)
                if now+delay+45>self.deadline:
                    raise Budget("Time budget reached; restore this checkpoint")
                if delay==0:
                    self.next=now+self.interval
                    self.requests+=1
                    return
            time.sleep(min(delay,30))

    def hold(self,delay):
        with self.lock:
            self.next=max(self.next,time.monotonic()+max(0,delay))

    def __call__(self,queries):
        args=",".join(f"$q{i}:String!,$c{i}:String" for i in range(len(queries)))
        fields=" ".join(
            f"w{i}:search(type:ISSUE,query:$q{i},first:100,after:$c{i})"
            "{issueCount pageInfo{endCursor hasNextPage} nodes{... on PullRequest{"
            "number headRefOid state createdAt updatedAt mergedAt repository{nameWithOwner}}}}"
            for i in range(len(queries)))
        query=("query("+args+') { repository(owner:"lefttosolve2",name:"open-math-agents"){nameWithOwner databaseId} '
               +"rateLimit{cost remaining resetAt} "+fields+" }")
        variables={}
        for i,(text,cursor) in enumerate(queries):
            variables["q"+str(i)],variables["c"+str(i)]=text,cursor
        payload,errors=self.post(query,variables)
        replies=[]
        for i in range(len(queries)):
            key=f"w{i}"
            problem=next((e for e in errors if not e.get("path") or e["path"][0]==key),None)
            replies.append((payload.get(key),str(problem.get("message","GraphQL error"))[:200] if problem else None))
        return replies

    def pin(self,numbers):
        fields=" ".join(f"p{n}:pullRequest(number:{n}){{number headRefOid updatedAt}}" for n in numbers)
        query=('query{repository(owner:"lefttosolve2",name:"open-math-agents"){nameWithOwner databaseId '
               +fields+"} rateLimit{cost remaining resetAt}}")
        payload,errors=self.post(query,{})
        rows={}
        for n in numbers:
            has_error=any(e.get("path",[])[:2] in ([],["repository"],["repository","p"+str(n)]) for e in errors)
            row=payload["repository"].get("p"+str(n)) or {}
            if not has_error and row.get("number")==n and OID.fullmatch(row.get("headRefOid") or "") and row.get("updatedAt"):
                rows[n]=row
        return rows

    def post(self,query,variables):
        self.wait_turn()
        req=request.Request("https://api.github.com/graphql",
            data=json.dumps({"query":query,"variables":variables}).encode(),
            headers={"Authorization":"Bearer "+self.token,"Content-Type":"application/json",
                     "User-Agent":"math-work-scoped-census"})
        started=time.monotonic()
        try:
            with request.urlopen(req,timeout=45) as resp:
                raw=resp.read();data=json.loads(raw)
                request_id=resp.headers.get("X-GitHub-Request-Id")
        except error.HTTPError as exc:
            if exc.code in (403,429):
                retry=exc.headers.get("Retry-After")
                remaining=exc.headers.get("X-RateLimit-Remaining")
                if remaining=="0":
                    self.hold(int(exc.headers.get("X-RateLimit-Reset","0"))-time.time()+2)
                elif retry and retry.isdigit():
                    self.hold(int(retry)+1)
                else:
                    raise Budget(f"HTTP {exc.code} without a bounded retry instruction") from exc
                raise Retry(f"GitHub HTTP {exc.code}") from exc
            if exc.code in (500,502,503,504):
                self.hold(5);raise Retry(f"GitHub HTTP {exc.code}") from exc
            raise
        except (OSError,ValueError) as exc:
            self.hold(5);raise Retry(type(exc).__name__) from exc
        errors=data.get("errors",[])
        payload=data.get("data") or {}
        rate=payload.get("rateLimit")
        if rate:
            with self.lock:
                self.cost+=rate["cost"]
                self.last_response={"elapsed_seconds":round(time.monotonic()-started,3),
                                    "bytes":len(raw),"request_id":request_id,**rate}
            if rate["remaining"]<12:
                self.hold(epoch(rate["resetAt"])-time.time()+2)
        identity=payload.get("repository") or {}
        if any(e.get("type") in ("RATE_LIMITED","RATE_LIMIT") for e in errors):
            if not rate:
                raise Budget("GitHub reported GraphQL throttling without its reset time")
            self.hold(max(60,epoch(rate["resetAt"])-time.time()+2))
        if identity.get("databaseId")!=1471973920 or identity.get("nameWithOwner","").lower()!=REPO:
            if errors:raise Retry("Repository identity unavailable in partial GitHub response")
            raise Budget("GitHub did not identify the authorized public upstream repository")
        return payload,errors


class Census:
    def __init__(self,out,horizon):
        self.out=out;out.mkdir(parents=True,exist_ok=True)
        self.db=sqlite3.connect(out/"census.sqlite")
        self.db.executescript("""
            CREATE TABLE IF NOT EXISTS config(key TEXT PRIMARY KEY,value TEXT);
            CREATE TABLE IF NOT EXISTS windows(phase TEXT,lo INT,hi INT,state TEXT,expected INT,
              cursor TEXT,pages INT DEFAULT 0,tries INT DEFAULT 0,last_error TEXT,
              PRIMARY KEY(phase,lo,hi));
            CREATE TABLE IF NOT EXISTS observations(phase TEXT,lo INT,hi INT,number INT,head TEXT,
              state TEXT,created TEXT,updated TEXT,merged TEXT,observed TEXT,
              PRIMARY KEY(phase,lo,hi,number));
            CREATE TABLE IF NOT EXISTS requests(id INTEGER PRIMARY KEY,started TEXT,finished TEXT,
              aliases INT,successes INT,errors INT);
            CREATE TABLE IF NOT EXISTS recovered_pins(number INT,updated TEXT,head TEXT,observed TEXT,
              PRIMARY KEY(number,updated,head));
        """)
        with self.db:
            for key,val in (("repo",REPO),("version",VERSION),("horizon",str(horizon))):
                self.db.execute("INSERT OR IGNORE INTO config VALUES(?,?)",(key,val))
                if self.db.execute("SELECT value FROM config WHERE key=?",(key,)).fetchone()[0]!=val:
                    raise ValueError("Checkpoint repository, horizon, or version mismatch")
            self.horizon=horizon
            for phase,low in (("open",epoch(CREATED)),("merged",horizon-7*86400)):
                self.seed(phase,low,horizon,4*3600)

    def seed(self,phase,lo,hi,step):
        for start in range(lo,hi+1,step):
            self.db.execute("INSERT OR IGNORE INTO windows(phase,lo,hi,state) VALUES(?,?,?,'TODO')",
                            (phase,start,min(start+step-1,hi)))

    def query(self,w):
        phase,lo,hi,*_=w
        qualifiers={"open":"is:open created:","merged":"is:merged merged:",
                    "changed":"updated:>"+iso(self.horizon)+" created:"}[phase]
        return f"repo:{REPO} is:pr {qualifiers}{iso(lo)}..{iso(hi)}",w[4]

    def split(self,w,parts):
        phase,lo,hi=w[:3];where=(phase,lo,hi)
        if lo>=hi: raise ValueError("Cannot split a single second")
        width=(hi-lo+parts)//parts
        self.db.execute("DELETE FROM observations WHERE phase=? AND lo=? AND hi=?",where)
        self.db.execute("UPDATE windows SET state='SPLIT',cursor=NULL WHERE phase=? AND lo=? AND hi=?",where)
        self.seed(phase,lo,hi,width)

    def retry(self,w,message):
        phase,lo,hi,expected,cursor,tries=w
        self.db.execute("DELETE FROM observations WHERE phase=? AND lo=? AND hi=?",(phase,lo,hi))
        self.db.execute("UPDATE windows SET cursor=NULL,pages=0,expected=NULL,tries=tries+1,last_error=? "
                        "WHERE phase=? AND lo=? AND hi=?",(message,phase,lo,hi))
        if tries>=1 and lo<hi:
            self.split(w,2)
        elif tries>=2:
            self.db.execute("UPDATE windows SET state='BLOCKED' WHERE phase=? AND lo=? AND hi=?",(phase,lo,hi))

    def page(self,w,result):
        phase,lo,hi,expected,cursor,tries=w
        count=result["issueCount"];nodes=result["nodes"];page=result["pageInfo"]
        if type(count) is not int or count<0 or not isinstance(nodes,list) or type(page["hasNextPage"]) is not bool:
            raise ValueError("Malformed search response")
        if expected is not None and count!=expected:
            raise ValueError("Window count changed between pages")
        if count>100 and lo<hi:
            parts=max(2,min(64,(count+79)//80))
            self.split(w,parts)
            return
        if count>1000:
            raise ValueError("An indivisible search second exceeds GitHub's 1000-result cap")
        old=self.db.execute("SELECT COUNT(*) FROM observations WHERE phase=? AND lo=? AND hi=?",
                            (phase,lo,hi)).fetchone()[0]
        if len(nodes)!=min(100,count-old):
            raise ValueError("Short search page")
        rows=[];when=iso(time.time())
        for p in nodes:
            if not p or p.get("repository",{}).get("nameWithOwner","").lower()!=REPO:
                raise ValueError("Missing or foreign search node")
            n=p["number"];head=p.get("headRefOid")
            if type(n) is not int or n<1: raise ValueError("Invalid PR number")
            if head is not None and not OID.fullmatch(head):raise ValueError("Invalid head object ID")
            rows.append((phase,lo,hi,n,head,p["state"],p["createdAt"],p["updatedAt"],p.get("mergedAt"),when))
        self.db.executemany("INSERT INTO observations VALUES(?,?,?,?,?,?,?,?,?,?)",rows)
        more=page["hasNextPage"];next_cursor=page["endCursor"]
        if more!=(old+len(rows)<count) or (more and (not next_cursor or next_cursor==cursor)):
            raise ValueError("Cursor or result total does not reconcile")
        self.db.execute("UPDATE windows SET state=?,expected=?,cursor=?,pages=pages+1,last_error=NULL "
                        "WHERE phase=? AND lo=? AND hi=?",("TODO" if more else "DONE",count,next_cursor if more else None,phase,lo,hi))

    def run(self,api,aliases,parallel,max_requests):
        sent=0
        while True:
            active=self.db.execute("SELECT 1 FROM windows WHERE phase!='changed' AND state='TODO' LIMIT 1").fetchone()
            if not active:
                with self.db:
                    self.seed("changed",epoch(CREATED),self.horizon,self.horizon-epoch(CREATED)+1)
            todo=self.db.execute("SELECT phase,lo,hi,expected,cursor,tries FROM windows WHERE state='TODO' "
                                 "AND (?=0 OR phase!='changed') ORDER BY tries,phase,lo "
                                 "LIMIT ?",(int(bool(active)),aliases*parallel)).fetchall()
            if not todo:
                # Re-check only missing head IDs, once per invocation. Keep changed snapshots distinct.
                absent=self.db.execute("SELECT DISTINCT o.number FROM observations o WHERE o.head IS NULL AND "
                    "NOT EXISTS(SELECT 1 FROM recovered_pins p WHERE p.number=o.number AND p.updated=o.updated) "
                    "ORDER BY o.number").fetchall()
                for idx in range(0,len(absent),24):
                    if max_requests and sent>=max_requests:break
                    chunk=[n for (n,) in absent[idx:idx+24]]
                    pins=api.pin(chunk);sent+=1
                    with self.db:
                        self.db.executemany("INSERT OR IGNORE INTO recovered_pins VALUES(?,?,?,?)",
                            [(n,row["updatedAt"],row["headRefOid"],iso(time.time())) for n,row in pins.items()])
                return
            room=max_requests-sent if max_requests else parallel
            if room<=0:return
            groups=[todo[i:i+aliases] for i in range(0,len(todo),aliases)][:min(parallel,room)]
            started=iso(time.time())
            with ThreadPoolExecutor(max_workers=parallel) as pool:
                jobs={pool.submit(api,[self.query(w) for w in group]):group for group in groups}
                for future in as_completed(jobs):
                    group=jobs[future];sent+=1
                    try:
                        results=future.result()
                    except Retry as exc:
                        # Reduce the number of aliases per call before forcing expensive index slicing.
                        if aliases>1:aliases=max(1,aliases//2);continue
                        results=[(None,str(exc))]*len(group)
                    if len(results)!=len(group):raise RuntimeError("Missing alias responses")
                    ok=0
                    for w,(result,msg) in zip(group,results):
                        try:
                            with self.db:
                                if msg or result is None: raise ValueError(msg or "Missing alias")
                                self.page(w,result)
                            ok+=1
                        except (KeyError,TypeError,ValueError,sqlite3.IntegrityError) as exc:
                            with self.db:self.retry(w,str(exc)[:250])
                    with self.db:
                        self.db.execute("INSERT INTO requests(started,finished,aliases,successes,errors) VALUES(?,?,?,?,?)",
                                        (started,iso(time.time()),len(group),ok,len(group)-ok))

    def report(self,api,stop):
        summary={"repository":REPO,"horizon":iso(self.horizon),"observed_through":iso(time.time()),"error":stop,
                 "coverage":{},"requests_this_pass":api.requests,"graphql_points_this_pass":api.cost}
        complete=not stop
        for phase,start in (("open",epoch(CREATED)),("merged",self.horizon-7*86400),("changed",epoch(CREATED))):
            leaves=self.db.execute(
                "SELECT w.lo,w.hi,w.state,w.expected,COUNT(o.number) FROM windows w LEFT JOIN observations o "
                "ON w.phase=o.phase AND w.lo=o.lo AND w.hi=o.hi WHERE w.phase=? AND w.state!='SPLIT' "
                "GROUP BY w.lo,w.hi,w.state,w.expected ORDER BY w.lo",(phase,)).fetchall()
            at=start;ok=True;done=0;counted=0
            for lo,hi,state,expected,n in leaves:
                ok=ok and lo==at and hi>=lo and state=="DONE" and expected==n
                at=hi+1
                if state=="DONE":done+=1;counted+=n
            ok=ok and at==self.horizon+1
            if phase=="open" and counted==0:
                ok=False  # an entirely empty indexed population cannot certify this active project
            complete=complete and ok
            summary["coverage"][phase]={"first":iso(start),"last":iso(self.horizon),
                        "done_leaves":done,"all_leaves":len(leaves),"observations":counted,"complete":ok}
        pending=[dict(phase=p,lo=iso(l),hi=iso(h),state=s,error=e) for p,l,h,s,e in self.db.execute(
                 "SELECT phase,lo,hi,state,last_error FROM windows WHERE state IN ('TODO','BLOCKED') ORDER BY phase,lo")]
        # An unrelated or newer result cannot resolve a null head in an older observation.
        unpinned=[n for (n,) in self.db.execute("SELECT DISTINCT o.number FROM observations o WHERE o.head IS NULL AND "
                  "NOT EXISTS(SELECT 1 FROM recovered_pins p WHERE p.number=o.number AND p.updated=o.updated) ORDER BY o.number")]
        rows=self.db.execute("SELECT number,head FROM observations WHERE head IS NOT NULL UNION "
                             "SELECT number,head FROM recovered_pins ORDER BY number,head")
        summary["followup_pins"]=self.db.execute("SELECT count(*) FROM recovered_pins").fetchone()[0]
        groups,queries=self.db.execute("SELECT count(*),COALESCE(SUM(aliases),0) FROM requests").fetchone()
        summary["recorded_search_http_responses"]=groups
        summary["recorded_search_aliases"]=queries
        fh=self.out/"heads.tsv.tmp";total=0
        with fh.open("w") as f:
            for n,h in rows:
                f.write(f"{n}\t{h}\n");total+=1
        fh.replace(self.out/"heads.tsv")
        summary.update(coverage_complete=bool(complete and not unpinned),unique_pr_head_pairs=total,unresolved_prs=unpinned,
                       incomplete_windows=pending,scope="Open PRs by creation horizon; seven days of merges by merge "
                       "horizon; later-changed PRs existing by the horizon conservatively included to cover reopen/close "
                       "or head-change races. All base branches, all authors, all titles. Search is indexed and mutable. "
                       "These are head IDs only, not path-level verification. Check a final delta near the time of claim.")
        (self.out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
        return summary


def benchmark(api,manifest,out):
    """One single-alias request, then five fresh aliases. No retry or production census."""
    src=json.loads(manifest.read_text());windows=src["windows"]
    if src["repository"]!=REPO or len(windows)!=6:raise ValueError("Expected six historical windows")
    dst=out/"benchmark.json";out.mkdir(parents=True,exist_ok=True)
    result={"repository":REPO,"source":src["source"],"observed_at":iso(time.time()),
            "groups":[],"success":False,"error":None}
    try:
        for group in (windows[:1],windows[1:]):
            queries=[(f"repo:{REPO} is:pr is:open created:{iso(w['lo'])}..{iso(w['hi'])}",None) for w in group]
            entry={"aliases":len(group),"queries":[q for q,_ in queries],"observations":[]}
            result["groups"].append(entry)
            started=time.monotonic()
            try:answers=api(queries)
            finally:entry["wall_seconds"]=round(time.monotonic()-started,3)
            entry["response"]=api.last_response.copy()
            for w,(page,error) in zip(group,answers,strict=True):
                if error or not page:raise ValueError(error or "Empty query response")
                nodes=page["nodes"];total=page["issueCount"]
                if len(nodes)!=total or page["pageInfo"]["hasNextPage"]:raise ValueError("Incomplete benchmark window")
                pairs={}
                for node in nodes:
                    if (not node or node["repository"]["nameWithOwner"].lower()!=REPO
                        or type(node["number"]) is not int or not OID.fullmatch(node.get("headRefOid") or "")):
                        raise ValueError("Repository/ID/immutable head missing in benchmark")
                    pairs[node["number"]]=node["headRefOid"]
                if len(pairs)!=total:raise ValueError("Duplicate PR in benchmark")
                previous=set(w["past_numbers"])
                entry["observations"].append({"count":total,"previous":w["past_count"],
                    "added_ids":sorted(set(pairs)-previous),"removed_ids":sorted(previous-set(pairs)),
                    "immutable_heads":[[n,pairs[n]] for n in sorted(pairs)]})
        result["success"]=True
    except Exception as exc:
        result["error"]=f"{type(exc).__name__}: {exc}"
    result["requests"]=api.requests;result["graphql_points"]=api.cost
    dst.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ("success","requests","graphql_points","error")}))
    return result["success"]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--state",type=Path,required=True)
    p.add_argument("--until")
    p.add_argument("--benchmark",type=Path,help="Run only the two-request upstream GraphQL benchmark")
    p.add_argument("--aliases",type=int,default=6)
    p.add_argument("--parallel",type=int,default=2)
    p.add_argument("--requests-per-minute",type=int,default=18)
    p.add_argument("--max-requests",type=int,default=0)
    p.add_argument("--minutes",type=int,default=90)
    p.add_argument("--retry-blocked",action="store_true",help="Retry only explicitly blocked leaves")
    args=p.parse_args()
    if (not 1<=args.aliases<=12 or not 1<=args.parallel<=3 or not 1<=args.requests_per_minute<=25
        or not 1<=args.minutes<=330 or args.max_requests<0):
        p.error("Invalid bounded request configuration")
    if args.benchmark:
        if args.until:p.error("Benchmark does not take a census horizon")
        api=GitHub(args.requests_per_minute,time.monotonic()+args.minutes*60)
        sys.exit(0 if benchmark(api,args.benchmark,args.state) else 2)
    if not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ",args.until or ""):
        p.error("A full census takes --until YYYY-MM-DDTHH:MM:SSZ")
    horizon=epoch(args.until)
    if not epoch(CREATED)<horizon<=int(time.time()):p.error("Horizon must be past and inside the repository's lifetime")
    census=Census(args.state,horizon)
    if args.retry_blocked:
        with census.db:census.db.execute("UPDATE windows SET state='TODO',tries=0 WHERE state='BLOCKED'")
    api=GitHub(args.requests_per_minute,time.monotonic()+args.minutes*60)
    failure=None
    try:census.run(api,args.aliases,args.parallel,args.max_requests)
    except Exception as exc:failure=f"{type(exc).__name__}: {exc}"
    summary=census.report(api,failure);census.db.close()
    print(json.dumps({k:summary[k] for k in ("coverage_complete","unique_pr_head_pairs","requests_this_pass",
                                              "graphql_points_this_pass","error")}))
    sys.exit(0 if summary["coverage_complete"] else 2)
