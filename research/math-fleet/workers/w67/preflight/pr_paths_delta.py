"""Extend a completed v4 PR inventory. This entrypoint only reads GitHub and its input.

python pr_paths_delta.py --base pr-path-coverage/coverage.sqlite --state pr-path-delta \
    --until 2026-12-05T05:00:00Z --scanner research/math-fleet/workers/w67/preflight/pr_paths.py

Run the same command with the same state directory to resume. For a later interval, use
this completed delta's coverage.sqlite as --base and choose a new --state and --until.
Requires GH_TOKEN for the changed-PR head lookup. summary.json reports this delta only.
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

SCHEMA = "math-work-pr-delta-v1"
LOWER = "2026-11-25T00:00:00Z"
PHASES = {"created": "created", "updated": "updated", "merged": "merged", "moved": "created"}


def scanner_module(path):
    spec = importlib.util.spec_from_file_location("w67_inventory", path)
    if spec is None or spec.loader is None:
        raise ValueError("Cannot load verified base scanner")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fingerprint(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def incomplete_window(db, label, first, stop):
    window = db.execute("SELECT stop,cursor,complete FROM windows WHERE phase=?", (label,)).fetchone()
    if window != (stop, stop+1, 1):
        return "search still has unexamined seconds"
    next_second = first
    for lo,hi,reported,count in db.execute("""
        SELECT w.lo,w.hi,w.total,COUNT(m.number) FROM coverage_windows w
        LEFT JOIN window_members m ON m.phase=w.phase AND m.lo=w.lo
        WHERE w.phase=? GROUP BY w.lo,w.hi,w.total ORDER BY w.lo""", (label,)):
        if lo != next_second or hi < lo or reported != count:
            return "window counts or boundaries do not reconcile"
        next_second = hi + 1
    if next_second != stop + 1:
        return "missing final search interval"
    for left,right in (("members","window_members"),("window_members","members")):
        diff=db.execute(f"SELECT number FROM {left} WHERE phase=? EXCEPT "
                        f"SELECT number FROM {right} WHERE phase=? LIMIT 1",(label,label)).fetchone()
        if diff is not None:
            return "window observations do not equal the phase PR inventory"
    return None


def evidence(db):
    # A missing Git tree or missing stable, full PR diff can never imply an absent file.
    return db.execute("""
      WITH ids AS (SELECT DISTINCT number FROM members)
      SELECT ids.number,h.sha,
        CASE WHEN c.sha IS NOT NULL AND c.proofs IS NULL THEN '{}'
             WHEN c.sha IS NOT NULL AND t.oid IS NOT NULL THEN t.hits
             ELSE d.hits END,
        CASE WHEN c.sha IS NOT NULL AND (c.proofs IS NULL OR t.oid IS NOT NULL) THEN 'git'
             WHEN d.number IS NOT NULL THEN 'complete_changed_files' END
      FROM ids LEFT JOIN heads h ON h.number=ids.number
      LEFT JOIN checked c ON c.sha=h.sha LEFT JOIN trees t ON t.oid=c.proofs
      LEFT JOIN fallback_pins p ON p.number=ids.number AND p.sha=h.sha
      LEFT JOIN diff_receipts d ON d.number=p.number AND d.sha=p.sha AND d.base=p.base
      ORDER BY ids.number""")


def inspect_base(path, mod):
    if not path.is_file():
        raise ValueError("Base database does not exist")
    db=sqlite3.connect(path.as_uri()+"?mode=ro&immutable=1", uri=True)
    try:
        cfg=dict(db.execute("SELECT k,v FROM config"))
        if (cfg.get("schema")!="pr-search-tree-v4" or cfg.get("repo")!=mod.REPO or
                set(json.loads(cfg["names"]))!={x.decode() for x in mod.NAMES}):
            raise ValueError("Base scanner schema, repository, or targets differ")
        if "delta_version" in cfg:
            if cfg["delta_version"]!=SCHEMA or cfg.get("delta_complete")!="1":
                raise ValueError("Previous delta did not complete")
            start, stop=int(cfg["delta_after"]),int(cfg["delta_until"])
            specs={label:(mod.epoch(LOWER) if label=="moved" else start+1,stop) for label in PHASES}
        else:
            if "refresh_stop" not in cfg or not db.execute("SELECT 1 FROM members LIMIT 1").fetchone():
                raise ValueError("Baseline has no completed inventory/refresh")
            stop=int(cfg["refresh_stop"])
            horizon=int(cfg["start"])
            specs={p:(mod.epoch(LOWER),t) for p,t in
                   (("open",horizon),("merged",horizon),("open_refresh",stop),("merged_refresh",stop))}
        for label,(lo,hi) in specs.items():
            why=incomplete_window(db,label,lo,hi)
            if why:
                raise ValueError(f"Base {label} incomplete: {why}")
        bad=next((n for n,_,hits,_ in evidence(db) if hits is None),None)
        if bad is not None:
            raise ValueError(f"Base PR {bad} has no verified path result")
        return stop
    finally:
        db.close()


class Delta:
    def __init__(self,mod,base,state,cutoff,minutes,chunk):
        self.mod,self.base,self.state,self.cutoff=mod,base.resolve(),state.resolve(),cutoff
        target=self.state/"coverage.sqlite"
        if self.base==target:
            raise ValueError("Use a separate state directory; the base is read-only")
        if self.base.with_name(self.base.name+"-wal").exists():
            raise ValueError("Use an exported standalone SQLite snapshot")
        if self.cutoff>int(time.time()):
            raise ValueError("The explicit cutoff must already have passed")
        digest=fingerprint(self.base)
        # Validate the parent once per output state, then bind every continuation to its exact bytes.
        if target.exists():
            with sqlite3.connect(target.as_uri()+"?mode=ro&immutable=1",uri=True) as prior:
                cfg=dict(prior.execute("SELECT k,v FROM config"))
            if (cfg.get("delta_version")!=SCHEMA or cfg.get("base_sha256")!=digest or
                    cfg.get("delta_until")!=str(cutoff)):
                raise ValueError("Output belongs to another cutoff/base or is not a delta checkpoint")
            lower=int(cfg["delta_after"])
        else:
            lower=inspect_base(self.base,mod)
        if cutoff<=lower:
            raise ValueError("Upper cutoff must be later than the parent's completed horizon")
        self.lower=lower
        self.audit=mod.Auditor(self.state,minutes*60,chunk)
        self.audit.db.close()
        self.db=sqlite3.connect(target.as_uri()+"?mode=rw",uri=True)
        self.audit.db=self.db
        self.db.execute("ATTACH DATABASE ? AS parent", (self.base.as_uri()+"?mode=ro&immutable=1",))
        with self.db:
            for k,v in (("delta_version",SCHEMA),("base_sha256",digest),("delta_after",str(lower)),
                        ("delta_until",str(cutoff))):
                self.audit.config(k,v)
            # Auditor creates two full-inventory phases on construction; delta phases are distinct.
            self.db.execute("DELETE FROM windows WHERE phase IN ('open','merged') AND predicate IN "
                            "('is:open',?) AND phase NOT IN (SELECT phase FROM coverage_windows)",
                            (f"is:merged merged:{mod.iso(self.audit.start-7*86400)}..{mod.iso(self.audit.start)}",))
            self.db.execute("CREATE TABLE IF NOT EXISTS delta_observed (phase TEXT, lo INTEGER, number INTEGER, "
                            "created TEXT, updated TEXT, merged TEXT, PRIMARY KEY (phase,lo,number))")
            for label,field in PHASES.items():
                lo=mod.epoch(LOWER) if label=="moved" else lower+1
                self.db.execute("INSERT OR IGNORE INTO windows(phase,predicate,stop,cursor,span) "
                                "VALUES(?,?,?,?,?)",(label,field,cutoff,lo,cutoff-lo+1))

    def enumerate(self,label):
        field=PHASES[label]
        while True:
            lo,span,complete=self.db.execute("SELECT cursor,span,complete FROM windows WHERE phase=?",(label,)).fetchone()
            if complete:
                return
            hi=min(lo+span-1,self.cutoff)
            if label=="moved":
                # updated_at is mutable. Include every PR that already existed by the cutoff but whose
                # latest index update has moved beyond it. Membership in updated:>cutoff remains true
                # upon later edits. These conservative candidates are reported separately from bounded hits.
                extra=f" updated:>{self.mod.iso(self.cutoff)}"
            else:
                extra=" is:merged" if label=="merged" else ""
            query=f"repo:{self.mod.REPO} is:pr{extra} {field}:{self.mod.iso(lo)}..{self.mod.iso(hi)}"
            try:
                result=self.audit.search(query)
                total,rows=self.audit.rows(result,label,lo,hi)
                records=list(result["items"])
                if total>100 and hi>lo:
                    new_span=max(1,min((hi-lo+1)//2,(hi-lo+1)*75//total))
                    with self.db:
                        self.db.execute("UPDATE windows SET span=? WHERE phase=?",(new_span,label))
                    continue
                if total>1000:
                    raise RuntimeError(f"More than 1,000 results in one index second of {label}")
                for page in range(2,(total+99)//100+1):
                    part=self.audit.search(query,page=page)
                    count,more=self.audit.rows(part,label,lo,hi)
                    if count!=total:
                        raise self.mod.SplitWindow("Mutable count during pagination")
                    rows.extend(more)
                    records.extend(part["items"])
                if len(rows)!=total or len({r[1] for r in rows})!=total:
                    raise self.mod.SplitWindow("Count/unique IDs do not reconcile")
            except self.mod.SplitWindow:
                if hi==lo:
                    raise
                with self.db:
                    self.db.execute("UPDATE windows SET span=? WHERE phase=?", (max(1,(hi-lo+1)//2),label))
                continue
            with self.db:
                self.db.executemany("INSERT INTO delta_observed VALUES(?,?,?,?,?,?)",[
                    (label,lo,r["number"],r["created_at"],r.get("updated_at"),r["pull_request"].get("merged_at"))
                    for r in records])
                self.db.executemany("INSERT INTO window_members VALUES(?,?,?,?)",
                                    [(label,lo,n,date) for _,n,date in rows])
                self.db.executemany("INSERT OR IGNORE INTO members VALUES(?,?,?)",rows)
                self.db.execute("INSERT INTO coverage_windows VALUES(?,?,?,?,?)",(label,lo,hi,total,self.mod.iso(time.time())))
                width=hi-lo+1
                next_span=max(1,min(3*width,width*82//max(total,1)))
                self.db.execute("UPDATE windows SET cursor=?,span=?,complete=?,pages=pages+1 WHERE phase=?",
                                (hi+1,next_span,int(hi==self.cutoff),label))
            print(f"{label} {self.mod.iso(lo)}..{self.mod.iso(hi)}: {total} observations",flush=True)

    def pin_and_verify(self):
        # Bind all active delta IDs in bulk, including opaque batches and old reopened PRs.
        # Previously recorded pins stay immutable on resume. Missing metadata is retried.
        with self.db:
            self.db.execute("INSERT OR IGNORE INTO heads(number,sha) SELECT DISTINCT number,NULL FROM members")
        missing=[n for n, in self.db.execute("SELECT number FROM heads WHERE sha IS NULL ORDER BY number")]
        self.audit.fallback_pins(missing)
        with self.db:
            self.db.execute("INSERT OR IGNORE INTO checked SELECT c.* FROM "
                            "(SELECT DISTINCT sha FROM heads WHERE sha IS NOT NULL) h "
                            "JOIN parent.checked c ON h.sha=c.sha")
            self.db.execute("INSERT OR IGNORE INTO trees SELECT t.* FROM "
                            "(SELECT DISTINCT proofs FROM checked WHERE proofs IS NOT NULL) c "
                            "JOIN parent.trees t ON c.proofs=t.oid")
            self.db.execute("INSERT OR IGNORE INTO diff_receipts SELECT d.* FROM fallback_pins p "
                            "JOIN parent.diff_receipts d ON p.number=d.number AND p.sha=d.sha AND p.base=d.base")
        self.audit.scan()

    def report(self,fault):
        done=True
        windows={}
        for label in PHASES:
            first=self.mod.epoch(LOWER) if label=="moved" else self.lower+1
            issue=incomplete_window(self.db,label,first,self.cutoff)
            if issue: done=False
            count=self.db.execute("SELECT COUNT(*) FROM members WHERE phase=?",(label,)).fetchone()[0]
            qualifier=f"{PHASES[label]}:{self.mod.iso(first)}..{self.mod.iso(self.cutoff)}"
            if label=="moved": qualifier+=f" updated:>{self.mod.iso(self.cutoff)}"
            if label=="merged": qualifier+=" is:merged"
            windows[label]={"qualifiers":qualifier,"first_index_second":self.mod.iso(first),"last_index_second":self.mod.iso(self.cutoff),
                            "complete":issue is None,"distinct_prs":count,"issue":issue}
        unresolved,matches=[],[]
        total=0
        for n,sha,raw,method in evidence(self.db):
            total+=1
            if raw is None:
                unresolved.append(n)
            elif json.loads(raw):
                phases=[k for k, in self.db.execute("SELECT phase FROM members WHERE number=? ORDER BY phase",(n,))]
                matches.append({"pr":n,"head":sha,"method":method,"files":json.loads(raw),"observed_by":phases,
                                "only_after_cutoff_evidence":phases==["moved"]})
        pin_from,pin_to=self.db.execute("SELECT MIN(observed),MAX(observed) FROM fallback_pins").fetchone()
        cfg=dict(self.db.execute("SELECT k,v FROM config"))
        complete=done and not unresolved and fault is None
        summary={"repository":self.mod.REPO,"baseline_sha256":cfg["base_sha256"],"after":self.mod.iso(self.lower),
                 "through_inclusive":self.mod.iso(self.cutoff),"last_checked":self.mod.iso(time.time()),
                 "coverage_complete":complete,"searches":windows,"distinct_prs":total,"unresolved":unresolved,
                 "head_pins_observed_from":pin_from,"head_pins_observed_through":pin_to,
                 "delta_matches":matches,"paths":sorted("proofs/"+x.decode() for x in self.mod.NAMES),
                 "error":fault,"method":"GitHub index-second intervals, immutable heads observed after search, and complete "
                 "version-bound file lists when Git refuses a tip. The moved group includes all states with index creation "
                 "at or before cutoff and latest update after it; this can include unrelated later edits. Parent results "
                 "are in the referenced parent receipt. GitHub indexing delays and deleted/inaccessible history limit reconstruction."}
        with self.db:
            self.db.execute("INSERT OR REPLACE INTO config VALUES('delta_complete',?)",(str(int(complete)),))
        temp=self.state/"summary.json.tmp"
        temp.write_text(json.dumps(summary,indent=2)+"\n")
        temp.replace(self.state/"summary.json")
        print(json.dumps({k:summary[k] for k in ("after","through_inclusive","coverage_complete","distinct_prs","unresolved","delta_matches","error")}),flush=True)
        return complete

    def run(self):
        fault=None
        try:
            for phase in PHASES:
                self.enumerate(phase)
            self.pin_and_verify()
        except Exception as exc:
            fault=f"{type(exc).__name__}: {exc}"
        try:
            return 0 if self.report(fault) else 2
        finally:
            self.db.close()


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base",type=Path,required=True)
    parser.add_argument("--state",type=Path,required=True)
    parser.add_argument("--until",required=True,help="Inclusive UTC cutoff, YYYY-MM-DDTHH:MM:SSZ")
    parser.add_argument("--scanner",type=Path,default=Path(__file__).with_name("pr_paths.py"))
    parser.add_argument("--minutes",type=int,default=90)
    parser.add_argument("--chunk",type=int,default=384)
    args=parser.parse_args()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z",args.until):
        parser.error("Specify an explicit UTC cutoff to the second")
    if not 1<=args.minutes<=350 or not 1<=args.chunk<=1024: parser.error("Invalid time or chunk budget")
    mod=scanner_module(args.scanner)
    raise SystemExit(Delta(mod,args.base,args.state,mod.epoch(args.until),args.minutes,args.chunk).run())
