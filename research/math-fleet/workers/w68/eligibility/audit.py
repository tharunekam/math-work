"""Read immutable Git directory objects from the certified W68 PR and fork inventory."""
import argparse
from collections import Counter
from contextlib import closing
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile
import time
import zipfile

REPO = "tharunekam/math-work"
UP, FORK = "lefttosolve2", "tharunekam"
DIRS = ("proofs", "reductions", "statements")
HERE = Path(__file__).resolve().parent
RUN = 47468757917
NATIVE_ARTIFACT = 15917524506
ZIP_SHA = "247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91"
NATIVE_SOURCE = "ad4f1f5b92f039f6588065a473bbc255206867cf"
W67_RUN = 47483022840
W67_COMMIT = "865ed1f7d06708de729e7de62260e0db78207ed0"
W67_SCOPE = "13f30515cff44e09d5244b97379e62c2e6635dca281d0be1995e410964f0e6eb"
HEADS_SHA = "4d1f70872d5921d6fb4283aa86b3229d16057e139fcd852ad6212de7c2fb7218"
OID = re.compile("[0-9a-f]{40}")


def module(path):
    spec = importlib.util.spec_from_file_location("pinned_source",path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def gh(route):
    result = subprocess.run(["gh","api",route],capture_output=True,check=True,timeout=70)
    return json.loads(result.stdout)


def archive(folder, ident, sha):
    path = folder/f"{ident}.zip"
    if not path.exists() or digest(path)!=sha:
        with path.open("wb") as f:
            subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{ident}/zip"],
                           stdout=f,check=True,timeout=150)
        if digest(path)!=sha: raise ValueError("Artifact archive digest mismatch")
    return zipfile.ZipFile(path)


def native(folder):
    names=["cache.sqlite","git-observations.jsonl","inventories.jsonl","summary.json"]
    with archive(folder,NATIVE_ARTIFACT,ZIP_SHA) as z:
        if sorted(z.namelist())!=names: raise ValueError("Native archive content changed")
        for name in names: z.extract(name,folder)
    report=json.loads((folder/"summary.json").read_text())
    if (report["complete"] is not True or report.get("error") or str(report["run"])!=str(RUN)
            or report["source_commit"]!=NATIVE_SOURCE):
        raise ValueError("Native source is incomplete or mismatched")
    if any(digest(folder/p)!=report[p+"_sha256"] for p in names[:-1]):
        raise ValueError("Native receipts differ from signed archive manifest")
    with closing(sqlite3.connect(f"file:{folder}/cache.sqlite?mode=ro",uri=True)) as db:
        roots=dict(db.execute("SELECT oid,root FROM commits"))
        proofs=dict(db.execute("SELECT oid,proofs FROM roots"))
    rows=[]; counts=Counter()
    with (folder/"git-observations.jsonl").open() as f:
        for line in f:
            stream,label,sha,proof_tree,_=json.loads(line)
            if stream.split("/")[0] not in (UP,FORK) or not OID.fullmatch(sha) or proofs[roots[sha]]!=proof_tree:
                raise ValueError("Native observation disagrees with cached Git object IDs")
            rows.append((stream,label,sha,roots[sha]));counts[stream]+=1
    for k,v in report["scans"].items():
        if not v["complete"] or not v["listing_complete"] or not v["checked"]==v["listed"]==counts[k]:
            raise ValueError("Incomplete observation stream")
    if set(counts)-set(report["scans"]):raise ValueError("Unexpected observation stream")
    return report,rows,proofs


def changes(files,scope):
    result=[]
    for name,entry in files.items():
        if entry["status"]=="unchanged":continue
        names=[name,entry["previous_filename"]] if entry["status"]=="renamed" else [name]
        for path in dict.fromkeys(names):
            if scope.target(path):result.append({"path":path,"destination":name,**entry})
    return result


def prior(folder,src,oldscope,scope,roots,proofs,pairs):
    """Only complete diffs bound to the same PR and head can supply changed-file evidence."""
    base=f"repos/{REPO}/actions/runs/{W67_RUN}"
    meta=gh(base)
    if (meta["head_sha"],meta["run_attempt"])!=(W67_COMMIT,1):raise ValueError("Wrong W67 source")
    arts=gh(base+"/artifacts?per_page=100")["artifacts"]
    union=f"w67-pins-union-{W67_RUN}-1"
    prefix=f"w67-pins-{W67_RUN}-1-"
    available=[a for a in arts if not a["expired"]]
    selected=[a for a in available if a["name"]==union] or [
        a for a in available if re.fullmatch(re.escape(prefix)+r"[0-9]",a["name"])]
    dirs,diffs,receipts={},{},[]
    request={"run":47479909902,"attempt":1}
    for a in selected:
        h=a["digest"].removeprefix("sha256:")
        if not re.fullmatch("[0-9a-f]{64}",h):raise ValueError("No W67 digest")
        with archive(folder,a["id"],h) as z:
            if a["name"]==union:
                info=json.loads(z.read("summary.json"))
                if info["producer"]!=request or info["manifest_sha256"]!=HEADS_SHA or info["errors"]:
                    raise ValueError("Invalid W67 union")
                listing=gzip.GzipFile(fileobj=z.open("union.jsonl.gz"))
            else:
                index=int(a["name"].removeprefix(prefix));listing=z.open(f"shard-{index}.jsonl")
                if json.loads(listing.readline())!=src.header(HEADS_SHA,10,index,request,oldscope):
                    raise ValueError("Invalid W67 shard header")
            with listing as f:
                for line in f:
                    r=json.loads(line);ev=r["evidence"];pair=(r["number"],r["sha"])
                    if ev["method"]=="git_tree" and ev["root"] in roots:kind="directory"
                    elif ev["method"]=="complete_diff" and pair in pairs:kind="diff"
                    else:continue
                    pin={"number":pair[0],"sha":pair[1],"base":None}
                    src.validate(pin,ev,oldscope)
                    if r!=src.pack_record(HEADS_SHA,pin,ev,oldscope):raise ValueError("Corrupt W67 record")
                    if kind=="directory":
                        root=ev["root"]; value=ev["directories"]
                        if value["proofs"]!=proofs[root] or (root in dirs and dirs[root]!=value):
                            raise ValueError("Conflicting immutable directories")
                        dirs[root]=value
                    else:diffs[pair]={"base":ev["observed_base"],"hits":changes(ev["files"],scope)}
        receipts.append({"id":a["id"],"sha256":h})
        (folder/f"{a['id']}.zip").unlink()
    return dirs,diffs,receipts


def root_dirs(raw):
    result=dict.fromkeys(DIRS); seen=set(); pos=0
    while pos<len(raw):
        sep=raw.index(b" ",pos);end=raw.index(b"\0",sep+1);name=raw[sep+1:end]
        if end+21>len(raw):raise ValueError("Truncated directory")
        if name in (b"proofs",b"reductions",b"statements"):
            mode=raw[pos:sep].lstrip(b"0")
            if name in seen or mode not in (b"40000",b"100644",b"100755",b"120000",b"160000"):
                raise ValueError("Invalid or repeated filing entry")
            seen.add(name)
            # A blob, symlink or gitlink cannot store tracked descendants in this repository.
            if mode==b"40000":result[name.decode()]=raw[end+1:end+21].hex()
        pos=end+21
    return result


def fetch_trees(helper,owner,group,kind,scope):
    with tempfile.TemporaryDirectory() as work:
        helper.git(["init","-q","--bare"],cwd=work)
        helper.git(["remote","add","origin",f"https://github.com/{owner}/open-math-agents.git"],cwd=work)
        helper.git(["config","remote.origin.promisor","true"],cwd=work)
        helper.git(["config","remote.origin.partialclonefilter","tree:0"],cwd=work)
        # Some servers deliver raw trees yet return a nonzero fetch status. Check all objects below.
        try:
            helper.git(["-c","protocol.version=2","-c","fetch.negotiationAlgorithm=noop","fetch","-q",
                        "--no-tags","--no-write-fetch-head","--no-auto-maintenance","--recurse-submodules=no",
                        "--filter=tree:0","--stdin","origin"],cwd=work,data=("\n".join(group)+"\n").encode(),timeout=150)
        except (RuntimeError,subprocess.SubprocessError):
            pass
        result={}
        with helper.Reader(work) as reader:
            for oid in group:
                try:data=reader.get(oid,b"tree")
                except ValueError as exc:
                    if not str(exc).startswith("Missing or unexpected"):raise
                    continue
                if hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()!=oid:
                    raise ValueError("Git directory object failed SHA1 verification")
                result[oid]=root_dirs(data) if kind=="root" else scope.matches(kind,data)
        return result


def config(out,key):
    db=sqlite3.connect(out/"cache.sqlite")
    db.execute("CREATE TABLE IF NOT EXISTS spec(value TEXT PRIMARY KEY)")
    old=db.execute("SELECT value FROM spec").fetchall()
    if old and old!=[(key,)]:raise ValueError("Incompatible resume checkpoint")
    db.execute("INSERT OR IGNORE INTO spec VALUES (?)",(key,))
    db.execute("CREATE TABLE IF NOT EXISTS trees(kind TEXT,oid TEXT,data TEXT,PRIMARY KEY(kind,oid))")
    db.execute("CREATE TABLE IF NOT EXISTS failures(kind TEXT,oid TEXT,tries INT,PRIMARY KEY(kind,oid))")
    db.execute("CREATE TABLE IF NOT EXISTS diffs(owner TEXT,n INT,version TEXT,data TEXT,PRIMARY KEY(owner,n,version))")
    db.commit()
    return db


def need(mapping,oid,owner,count=1):
    if oid:
        old,n=mapping.get(oid,(owner,0))
        mapping[oid]=(UP if UP in (old,owner) else FORK,n+count)


def scan(db,helper,kind,items,scope,deadline):
    stored={oid:json.loads(v) for oid,v in db.execute("SELECT oid,data FROM trees WHERE kind=?",(kind,))}
    retries=dict(db.execute("SELECT oid,tries FROM failures WHERE kind=?",(kind,)))
    missing=sorted(set(items)-set(stored),key=lambda oid:(retries.get(oid,0),-items[oid][1],oid))
    failures=[]
    for owner in (UP,FORK):
        pending=[x for x in missing if items[x][0]==owner]
        for start in range(0,len(pending),160):
            if time.monotonic()>=deadline:return stored,failures
            group=pending[start:start+160]
            reason="Git did not return all requested trees"
            try:values=fetch_trees(helper,owner,group,kind,scope)
            except (ValueError,RuntimeError,subprocess.SubprocessError,OSError) as exc:
                reason=str(exc)[:300];values={}
            missing_oids=[oid for oid in group if oid not in values]
            with db:
                db.executemany("INSERT OR REPLACE INTO trees VALUES (?,?,?)",
                               [(kind,oid,json.dumps(v)) for oid,v in values.items()])
                db.executemany("INSERT INTO failures VALUES (?,?,1) ON CONFLICT(kind,oid) DO UPDATE SET tries=tries+1",
                               [(kind,oid) for oid in missing_oids])
            if missing_oids:
                failures.append({"kind":kind,"count":len(missing_oids),"first":missing_oids[0],"error":reason})
                if not values and len(failures)>=6:break
            stored.update(values)
            if start%1600==0:print(f"{kind}: {len(stored)} verified directory entries",flush=True)
    return stored,failures


def stable_diff(owner,n,version,merged,scope):
    route=f"repos/{owner}/open-math-agents/pulls/{n}"
    def identity():
        p=gh(route)
        return (p["merge_commit_sha"] if merged else p["head"]["sha"],p["head"]["sha"],p["base"]["sha"],
                p["changed_files"],p["merged"] if merged else True)
    before=identity()
    if before[0]!=version or not before[4] or not 0<before[3]<=300:raise ValueError("Version changed or filing exceeds diff cap")
    files={}
    for page in range(1,(before[3]+99)//100+1):
        for row in gh(route+f"/files?per_page=100&page={page}"):
            key=row["filename"]
            if key in files:raise ValueError("Duplicate changed file")
            files[key]={"status":row["status"],"object":row["sha"]}
            if row["status"]=="renamed":files[key]["previous_filename"]=row["previous_filename"]
    if len(files)!=before[3] or identity()!=before:raise ValueError("Unstable or incomplete PR diff")
    return {"base":before[2],"head":before[1],"hits":changes(files,scope)}


def compare(seen,baseline):
    return {p:v for p,v in seen.items() if v!=baseline.get(p)},[p for p in baseline if p not in seen]


def run(args):
    folder,out=args.input,args.output
    folder.mkdir(parents=True,exist_ok=True);out.mkdir(parents=True,exist_ok=True)
    summary,rows,proofs=native(folder)
    main=[r for r in rows if r[0]==UP+"/final/main-control"]
    if len(main)!=1:raise ValueError("No unique canonical reference")
    _,_,base_sha,base_root=main[0]
    srcdir=args.source/"research/math-fleet/workers/w67/preflight"
    src=module(srcdir/"parallel/census.py");helper=src.load_helper(srcdir/"pr_paths.py")
    oldscope=src.Cohort(srcdir/"parallel/cohort.json",W67_SCOPE)
    oldscope.baseline=json.loads((srcdir/"parallel/canonical-receipt.json").read_text())["canonical_tree"]
    targets=json.loads((HERE/"targets.json").read_text())["targets"]
    cf=folder/"scope.json"
    cf.write_text(json.dumps({"schema":"w67-pr-path-cohort-v1","targets":targets,"canonical_commit":base_sha}))
    scope=src.Cohort(cf,digest(cf))
    db=config(out,json.dumps([1,ZIP_SHA,digest(cf)]))
    needs={}
    for stream,label,sha,root in rows:need(needs,root,stream.split("/")[0])
    pairs={(label,sha) for stream,label,sha,_ in rows if stream in (UP+"/open",UP+"/open_delta")}
    notice=None
    try:prior_roots,previous,archives=prior(folder,src,oldscope,scope,needs,proofs,pairs)
    except (OSError,subprocess.SubprocessError) as exc:
        notice=str(exc)[:280];prior_roots,previous,archives={},{},[]
    with db:db.executemany("INSERT OR REPLACE INTO trees VALUES ('root',?,?)",
                           [(r,json.dumps(v)) for r,v in prior_roots.items()])
    start=time.monotonic();seconds=args.minutes*60;deadline=start+seconds
    # Resolve the canonical tree before the bounded, resumable scan.
    cd,errors=scan(db,helper,"root",{base_root:(UP,1)},scope,deadline)
    if base_root not in cd:raise ValueError("Could not read canonical root: "+str(errors))
    baseline={}
    for d,oid in cd[base_root].items():
        if oid:
            result,errors=scan(db,helper,d,{oid:(UP,1)},scope,deadline)
            if oid not in result:raise ValueError("Missing canonical directory: "+str(errors))
            baseline.update(result[oid])
    dirs,errors=scan(db,helper,"root",needs,scope,start+seconds*.25)
    for r,value in dirs.items():
        if r in proofs and value["proofs"]!=proofs[r]:raise ValueError("Root/proofs cross-check failed")
    trees={}
    for d,share in zip(DIRS,(.58,.88,.97)):
        required={}
        for r,(owner,n) in needs.items():
            oid=proofs[r] if d=="proofs" else dirs.get(r,{}).get(d)
            need(required,oid,owner,n)
        trees[d],failed=scan(db,helper,d,required,scope,start+seconds*share)
        errors.extend(failed)

    confirmations={(o,n,v):json.loads(data) for o,n,v,data in db.execute("SELECT owner,n,version,data FROM diffs")}
    counts={t:Counter() for t in targets};requests=0
    outfile=out/"observations.jsonl.gz"
    with gzip.open(outfile,"wt") as f:
        for stream,label,sha,r in rows:
            if stream.endswith("/main-control"):continue
            owner=stream.split("/")[0]; is_pr=type(label) is int
            complete=previous.get((label,sha)) if stream in (UP+"/open",UP+"/open_delta") else None
            if is_pr and complete is None:complete=confirmations.get((owner,label,sha))
            directory=dirs.get(r)
            gap=directory is None or any(o and o not in trees[d] for d,o in (directory or {}).items())
            seen={}
            for d in DIRS:
                oid=proofs[r] if d=="proofs" else (directory or {}).get(d)
                seen.update(trees[d].get(oid,{}))
            diff,absent=compare(seen,baseline)
            if complete is None and is_pr and diff and requests<args.diff_limit and time.monotonic()<deadline:
                requests+=1
                try:value=stable_diff(owner,label,sha,"/merged" in stream,scope)
                except (ValueError,KeyError,subprocess.SubprocessError,OSError) as exc:value={"error":str(exc)[:250]}
                confirmations[owner,label,sha]=complete=value
                if "error" not in value:
                    with db:db.execute("INSERT OR REPLACE INTO diffs VALUES (?,?,?,?)",(owner,label,sha,json.dumps(value)))
            item={"stream":stream,"label":label,"version":sha}
            if complete is not None and "hits" in complete:
                hits=complete["hits"];changed={scope.target(v["path"]) for v in hits}
                for t in targets:counts[t]["verified_changed_file" if t in changed else "complete_diff_no_filing"]+=1
                if not hits:continue
                item.update(method="complete_diff",changes=hits,base=complete["base"])
            else:
                affected={scope.target(p) for p in diff}; absence={scope.target(p) for p in absent}
                for t in targets:
                    key=("divergent_unattributed" if t in affected else "tree_coverage_gap" if gap else
                         "canonical_path_absent_history_ambiguous" if t in absence else "no_divergent_head_path")
                    counts[t][key]+=1
                if diff:item.update(method="unattributed_head_difference",paths=diff)
                elif gap or absent:item.update(method="unresolved",incomplete_trees=gap,absent=None if gap else absent)
                else:continue
            print(json.dumps(item,separators=(",",":")),file=f)
    report={"status":"INITIAL_SNAPSHOT_ONLY","claim_clearance":False,"baseline_run":RUN,"source_archive_sha256":ZIP_SHA,
            "canonical_main":base_sha,"canonical_root":base_root,"canonical_entries":baseline,"targets":targets,
            "native_merge_cutoff":summary["merged_since"],"native_started":summary["started"],"native_finished":summary["finished"],
            "w67_artifacts":archives,"w67_optional_error":notice,"w67_complete_diff_pairs":len(previous),
            "new_pr_diff_requests":requests,"counts_by_observation":counts,"directory_failures":errors,"observations_sha256":digest(outfile),
            "follow_up":"Resolve missing trees, ambiguous historical absences and divergent-head entries. Refresh open and recently merged PRs and fork branches since the native start through claim time. Recheck canonical paths, fleet ownership and the live signed queue."}
    (out/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    db.close()
    print(json.dumps(report,indent=1),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",required=True,type=Path)
    parser.add_argument("--input",type=Path,default=Path("eligibility-input"))
    parser.add_argument("--output",type=Path,default=Path("eligibility-result"))
    parser.add_argument("--minutes",type=int,default=100,choices=range(1,116),metavar="1..115")
    parser.add_argument("--diff-limit",type=int,default=24,choices=range(0,33),metavar="0..32")
    run(parser.parse_args())
