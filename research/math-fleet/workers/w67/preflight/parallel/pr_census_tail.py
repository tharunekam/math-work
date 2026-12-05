"""Extend an immutable PR-head census through an explicit second, with resumable search.

python3 -I pr_census_tail.py --base full-census-dir --state tail-dir --until YYYY-MM-DDTHH:MM:SSZ
A later tail may use a completed tail directory as its base. GH_TOKEN is read by the pinned engine.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sqlite3
import sys
import time

ENGINE_SHA = "c4cbb4482350050a3413271dd4ec4680710af024b127498ecd51dedadc943fea"
SCHEMA = "w67-fast-census-tail-v1"
DELTA_FIELDS = {"created_delta":"created", "updated_delta":"updated", "merged_delta":"merged"}


def sha256(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file,"sha256").hexdigest()


def load_engine(path):
    if sha256(path)!=ENGINE_SHA:
        raise ValueError("Census engine bytes differ from the tested revision")
    spec=importlib.util.spec_from_file_location("census_engine",path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_pins(path,m):
    with path.open() as file:
        for line in file:
            fields=line.rstrip("\n").split("\t")
            if (len(fields)!=2 or not re.fullmatch("[1-9][0-9]*",fields[0]) or
                    not m.OID.fullmatch(fields[1]) or fields[1]=="0"*40):
                raise ValueError("Malformed immutable manifest member")
            yield int(fields[0]),fields[1]


def pair_query(tail):
    sql="SELECT number,head FROM observations WHERE head IS NOT NULL UNION SELECT number,head FROM recovered_pins"
    if tail:
        sql+=" UNION SELECT number,head FROM base_heads UNION SELECT number,head FROM seen_heads"
    return sql+" ORDER BY number,head"


def unpinned(db):
    return [n for n, in db.execute("SELECT DISTINCT o.number FROM observations o WHERE head IS NULL AND NOT EXISTS "
                "(SELECT 1 FROM recovered_pins p WHERE p.number=o.number AND p.updated=o.updated) ORDER BY o.number")]


def intervals(db,phase,lo,hi):
    leaves=db.execute("""
        SELECT w.lo,w.hi,w.state,w.expected,COUNT(o.number) FROM windows w
        LEFT JOIN observations o ON o.phase=w.phase AND o.lo=w.lo AND o.hi=w.hi
        WHERE w.phase=? AND w.state!='SPLIT' GROUP BY w.lo,w.hi ORDER BY w.lo""",(phase,))
    cursor=lo;complete=True;total=0;count=0;pending=[]
    for lower,upper,state,expected,observed in leaves:
        if lower!=cursor or upper<lower or state!="DONE" or expected!=observed:
            pending.append([lower,upper,state,expected,observed]);complete=False
        cursor=upper+1;count+=1;total+=observed
    return {"first":lo,"last":hi,"leaves":count,"indexed_observations":total,
            "complete":complete and cursor==hi+1,"incomplete_windows":pending}


def bounds(m,after,until):
    return {**{phase:(after+1,until) for phase in DELTA_FIELDS},
            "changed":(m.epoch(m.CREATED),until)}


def inspect_base(m,directory,expected):
    path=directory/"census.sqlite";pins=directory/"heads.tsv";report=directory/"summary.json"
    if any(path.with_name(path.name+s).exists() for s in ("-wal","-journal")):
        raise ValueError("Use the closed census snapshot from the artifact")
    summary=json.loads(report.read_text())
    if summary.get("coverage_complete") is not True or summary.get("error") or summary.get("repository")!=m.REPO:
        raise ValueError("Incomplete or foreign base census")
    checksum=sha256(pins)
    if "heads_sha256" in summary and summary["heads_sha256"]!=checksum:
        raise ValueError("Base heads.tsv digest differs from its producer receipt")
    if expected and checksum!=expected:
        raise ValueError("Base heads.tsv digest does not match the supplied pin")
    db=sqlite3.connect(path.resolve().as_uri()+"?mode=ro&immutable=1",uri=True)
    try:
        config=dict(db.execute("SELECT key,value FROM config"))
        if config.get("version")!=m.VERSION or config.get("repo")!=m.REPO:
            raise ValueError("Unexpected base census version or repository")
        stop=int(config["horizon"]);tail="tail_schema" in config
        if summary.get("horizon")!=m.iso(stop) or unpinned(db):
            raise ValueError("Inconsistent base horizon or unresolved head")
        if tail:
            if config["tail_schema"]!=SCHEMA or summary.get("heads_sha256")!=checksum:
                raise ValueError("Previous tail schema or export differs")
            phases=bounds(m,int(config["after"]),stop)
        else:
            start=m.epoch(m.CREATED)
            phases={"open":(start,stop),"merged":(stop-7*86400,stop),"changed":(start,stop)}
        for phase,(lo,hi) in phases.items():
            item=intervals(db,phase,lo,hi)
            if not item["complete"] or (phase=="open" and not item["indexed_observations"]):
                raise ValueError(f"Missing count-complete base coverage for {phase}")
        count=0
        for actual,exported in zip(db.execute(pair_query(tail)),read_pins(pins,m),strict=True):
            if actual!=exported:raise ValueError("Base export and SQLite disagree about membership or heads")
            count+=1
        if count!=summary.get("unique_pr_head_pairs") or count==0:
            raise ValueError("Base pair count differs or is empty")
    finally:
        db.close()
    return stop,{"heads_sha256":checksum,"sqlite_sha256":sha256(path),"summary_sha256":sha256(report),"pairs":count}


def create_tail(m,base,state,after,until,parent):
    class Tail(m.Census):
        def seed(self,phase,lo,hi,step):
            # Skip the engine's two full-census initialization phases. Its post-search guard is reused.
            if phase not in ("open","merged"):super().seed(phase,lo,hi,step)

        def query(self,w):
            if w[0]=="changed":return super().query(w)
            qualifier=("is:merged " if w[0]=="merged_delta" else "")+DELTA_FIELDS[w[0]]
            return f"repo:{m.REPO} is:pr {qualifier}:{m.iso(w[1])}..{m.iso(w[2])}",w[4]

        def page(self,w,result):
            super().page(w,result)
            # Pagination resets or finer replacement windows must not discard observed valid SHA versions.
            for row in result["nodes"]:
                if (not row or (row.get("repository") or {}).get("nameWithOwner","").lower()!=m.REPO or
                        type(row.get("number")) is not int or row["number"]<1):
                    raise ValueError("Missing or foreign PR identity")
                head=row.get("headRefOid")
                if head is None:continue
                if not m.OID.fullmatch(head) or head=="0"*40:raise ValueError("Invalid observed head")
                self.db.execute("INSERT OR IGNORE INTO seen_heads VALUES(?,?,?,?,?,?,?)",
                    (row["number"],head,w[0],w[1],w[2],row["updatedAt"],m.iso(time.time())))

    census=Tail(state,until)
    with census.db:
        for key,value in (("tail_schema",SCHEMA),("after",str(after)),("parent",json.dumps(parent,sort_keys=True))):
            census.db.execute("INSERT OR IGNORE INTO config VALUES(?,?)",(key,value))
            if census.db.execute("SELECT value FROM config WHERE key=?",(key,)).fetchone()!=(value,):
                raise ValueError("Checkpoint parent, bounds, or schema differs")
        census.db.execute("CREATE TABLE IF NOT EXISTS base_heads(number INT,head TEXT,PRIMARY KEY(number,head))")
        census.db.execute("CREATE TABLE IF NOT EXISTS seen_heads(number INT,head TEXT,phase TEXT,lo INT,hi INT,"
                          "updated TEXT,observed TEXT,PRIMARY KEY(number,head))")
        if not census.db.execute("SELECT 1 FROM base_heads LIMIT 1").fetchone():
            census.db.executemany("INSERT INTO base_heads VALUES(?,?)",read_pins(base/"heads.tsv",m))
        elif any(a!=b for a,b in zip(census.db.execute("SELECT number,head FROM base_heads ORDER BY number,head"),
                                      read_pins(base/"heads.tsv",m),strict=True)):
            raise ValueError("Resumed inherited member table differs from the pinned base")
        for phase in DELTA_FIELDS:census.seed(phase,after+1,until,until-after)
    return census


def export(path,rows):
    tmp=path.with_suffix(path.suffix+".tmp");total=0
    with tmp.open("w") as file:
        for n,head in rows:
            file.write(f"{n}\t{head}\n");total+=1
    tmp.replace(path)
    return total


def report(m,census,api,after,until,parent,error):
    db=census.db;out=census.out
    coverage={name:intervals(db,name,lo,hi) for name,(lo,hi) in bounds(m,after,until).items()}
    for phase,item in coverage.items():
        item["query"]=census.query((phase,item["first"],item["last"],None,None))[0]
        item["distinct_indexed_prs"]=db.execute("SELECT COUNT(DISTINCT number) FROM observations WHERE phase=?",
                                               (phase,)).fetchone()[0]
    missing=unpinned(db)
    combined=pair_query(True)
    new=("SELECT * FROM ("+combined+") EXCEPT SELECT number,head FROM base_heads ORDER BY number,head")
    count=export(out/"heads.tsv",db.execute(combined))
    extra=export(out/"delta-heads.tsv",db.execute(new))
    if count!=parent["pairs"]+extra:
        raise ValueError("Combined manifest does not reconcile to the parent and additional pairs")
    summary={"schema":SCHEMA,"repository":m.REPO,"parent":parent,"after_exclusive":m.iso(after),
             "horizon":m.iso(until),"observed_through":m.iso(time.time()),"coverage":coverage,
             "coverage_complete":not error and not missing and all(v["complete"] for v in coverage.values()),
             "unresolved_prs":missing,"unique_pr_head_pairs":count,"additional_pr_head_pairs":extra,
             "heads_sha256":sha256(out/"heads.tsv"),"delta_heads_sha256":sha256(out/"delta-heads.tsv"),
             "requests_this_pass":api.requests,"graphql_points_this_pass":api.cost,"error":error,
             "limits":"The census covers GitHub-indexed IDs and observed immutable heads across all authors, states "
                      "and bases. Reopens/head changes are included by update time; the final guard adds any PR "
                      "created by cutoff but updated later. Index lag, deleted history and unobserved intermediate "
                      "head versions cannot be reconstructed. A head census does not establish Git path coverage."}
    tmp=out/"summary.json.tmp";tmp.write_text(json.dumps(summary,indent=2)+"\n");tmp.replace(out/"summary.json")
    return summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine",type=Path,default=Path(__file__).with_name("pr_census_fast.py"))
    parser.add_argument("--base",type=Path,required=True)
    parser.add_argument("--base-heads-sha256",help="Optionally verify an externally recorded pin of the parent heads.tsv")
    parser.add_argument("--state",type=Path,required=True)
    parser.add_argument("--until",required=True)
    parser.add_argument("--minutes",type=int,default=45)
    parser.add_argument("--max-requests",type=int,default=0)
    parser.add_argument("--retry-blocked",action="store_true")
    args=parser.parse_args()
    m=load_engine(args.engine)
    if (not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ",args.until) or
        not 1<=args.minutes<=330 or args.max_requests<0 or args.base.resolve()==args.state.resolve()):
        parser.error("Choose a separate state directory, finite budget, and explicit UTC cutoff")
    after,parent=inspect_base(m,args.base,args.base_heads_sha256);until=m.epoch(args.until)
    if not after<until<=int(time.time()):parser.error("Cutoff must be past and later than the parent horizon")
    dbpath=args.state/"census.sqlite"
    if dbpath.exists():
        with sqlite3.connect(dbpath.resolve().as_uri()+"?mode=ro",uri=True) as prior:
            cfg=dict(prior.execute("SELECT key,value FROM config"))
        if cfg.get("tail_schema")!=SCHEMA or cfg.get("parent")!=json.dumps(parent,sort_keys=True):
            parser.error("Output is not a checkpoint for this parent snapshot")
    c=create_tail(m,args.base,args.state,after,until,parent)
    if args.retry_blocked:
        with c.db:c.db.execute("UPDATE windows SET state='TODO',tries=0 WHERE state='BLOCKED'")
    api=m.GitHub(18,time.monotonic()+args.minutes*60);fault=None
    try:c.run(api,6,2,args.max_requests)
    except Exception as exc:fault=f"{type(exc).__name__}: {exc}"
    try:receipt=report(m,c,api,after,until,parent,fault)
    finally:c.db.close()
    print(json.dumps({k:receipt[k] for k in ("after_exclusive","horizon","coverage_complete","additional_pr_head_pairs",
                                             "unresolved_prs","error")}))
    return 0 if receipt["coverage_complete"] else 2


if __name__=="__main__":
    sys.exit(main())
