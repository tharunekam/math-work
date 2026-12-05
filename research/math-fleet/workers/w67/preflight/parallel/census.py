"""Verify scoped proof, direct reduction, and statement filings across immutable PR heads."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile
import time

REPO = "lefttosolve2/open-math-agents"
_spec = importlib.util.spec_from_file_location("pinned_filing_scope",Path(__file__).resolve().with_name("scope.py"))
_scope_module = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_scope_module)
Cohort = _scope_module.Cohort
DIRECTORIES = _scope_module.DIRECTORIES
HELPER_SHA = "ae983842a436313f093c446bde3a84c04d45c4672ec040c2828d880be3e8e617"
SCHEMA = "w67-dynamic-filing-census-v3"


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def valid_oid(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value) and value != "0"*40


def file_digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def source_request(path):
    item = json.loads(path.read_text())
    if not isinstance(item, dict) or set(item) != {"run", "attempt"}:
        raise ValueError("Expected producer run and attempt in shard request")
    if any(type(v) is not int or v <= 0 for v in item.values()):
        raise ValueError("Invalid producer run or attempt")
    return item


def pin_manifest(directory, request, expected_digest=None):
    source = json.loads((directory / "summary.json").read_text())
    if (source.get("repository") != REPO or source.get("coverage_complete") is not True
            or source.get("error") is not None or source.get("unresolved_prs") or source.get("incomplete_windows")):
        raise ValueError("Incomplete or mismatched producer summary")
    for key, request_key in [("producer_run_id","run"),("producer_run_attempt","attempt")]:
        if type(source.get(key)) is not int or source[key] != request[request_key]:
            raise ValueError("Producer run/attempt disagrees with the request")
    checksum = source.get("heads_sha256")
    if not isinstance(checksum,str) or not re.fullmatch(r"[0-9a-f]{64}",checksum):
        raise ValueError("Missing producer SHA256")
    if expected_digest is not None and checksum != expected_digest:
        raise ValueError("Manifest differs from the resolver's pinned digest")
    rows = {}
    h = hashlib.sha256()
    with (directory/"heads.tsv").open("rb") as f:
        for line in f:
            h.update(line)
            m = re.fullmatch(rb"([1-9][0-9]*)\t([0-9a-f]{40})\n",line)
            if not m or not valid_oid(m[2].decode()):
                raise ValueError("Invalid TSV number/head pair")
            n,sha = int(m[1]),m[2].decode()
            if (n,sha) in rows:
                raise ValueError(f"Duplicate pair for PR {n} at {sha}")
            rows[n,sha] = {"number":n,"sha":sha,"base":None}
    count=source.get("unique_pr_head_pairs")
    if type(count) is not int or not rows or len(rows) != count or h.hexdigest() != checksum:
        raise ValueError("TSV SHA256 or distinct pair count differs from complete producer receipt")
    return rows,checksum


def header(checksum, shards, index, request, scope):
    return {"schema": SCHEMA, "repository": REPO, "cohort":scope.describe(), "canonical_tree":scope.baseline, "manifest_sha256": checksum,
            "shards": shards, "shard": index, "producer":request}


def load_helper(path):
    if file_digest(path) != HELPER_SHA:
        raise ValueError("Unexpected Git/REST helper revision")
    spec = importlib.util.spec_from_file_location("w67_preflight_support", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if mod.REPO != REPO:
        raise ValueError("Preflight scope mismatch")
    return mod


def scan_git(mod, work, shas, scope):
    class VerifiedReader(mod.Reader):
        def get(self, sha, kind):
            raw = super().get(sha, kind)
            payload = kind + b" " + str(len(raw)).encode() + b"\0" + raw
            if hashlib.sha1(payload).hexdigest() != sha:
                raise ValueError("Git object ID mismatch")
            return raw

    mod.fetch(work, shas, "tree:0")
    with VerifiedReader(work) as reader:
        roots = {sha: mod.commit_root(reader, sha) for sha in shas}
    mod.fetch(work, sorted(set(roots.values())), "tree:0")
    dirs = {}
    with VerifiedReader(work) as reader:
        for root in set(roots.values()):
            entries=mod.tree_entries(reader,root,{d.encode() for d in DIRECTORIES})
            if any(mode!=b"40000" for mode,_ in entries.values()):
                raise ValueError("Filing directory is not a Git tree")
            dirs[root]={d:entries.get(d.encode(),(None,None))[1] for d in DIRECTORIES}
    trees={(d,oid) for by_dir in dirs.values() for d,oid in by_dir.items() if oid}
    hits={}
    if trees:
        oids=sorted({oid for _,oid in trees})
        for i in range(0,len(oids),384):mod.fetch(work,oids[i:i+384],"tree:0")
        with VerifiedReader(work) as reader:
            for d,oid in sorted(trees):
                hits[d,oid]=scope.matches(d,reader.get(oid,b"tree"))
    return {sha:{"method":"git_tree","root":root,"directories":dirs[root],
                 "hits":{p:v for d,oid in dirs[root].items() for p,v in hits.get((d,oid),{}).items()}}
            for sha,root in roots.items()}


def prepare_scope(scope,helper):
    if scope.baseline is not None:return
    mod=load_helper(helper)
    with tempfile.TemporaryDirectory() as directory:
        mod.git(["init","--bare","-q"],cwd=directory)
        mod.git(["remote","add","origin",mod.REMOTE],cwd=directory)
        evidence=scan_git(mod,directory,[scope.canonical],scope)[scope.canonical]
        validate({"number":1,"sha":scope.canonical,"base":None},evidence,scope)
        scope.baseline=evidence


def file_fallback(api, row, scope):
    n, head, base = row["number"], row["sha"], row["base"]
    if base is None:
        pr = api.api(f"repos/{REPO}/pulls/{n}")
        if pr["number"] != n or pr["head"]["sha"] != head or not valid_oid(pr["base"]["sha"]):
            raise ValueError("Metadata no longer identifies the manifest head")
        base = pr["base"]["sha"]
    with api.db:
        api.db.execute("DELETE FROM fallback_pins WHERE number != ? AND sha=?",(n,head))
        api.db.execute("INSERT OR REPLACE INTO fallback_pins VALUES(?,?,?,?)",(n,head,base,"manifest scanner"))
    api.file_fallback(head)
    result = api.db.execute("SELECT file_count,files,hits FROM diff_receipts WHERE number=? AND sha=? AND base=?",
                            (n, head, base)).fetchone()
    if not result:
        raise ValueError("Complete stable diff unavailable")
    count, raw_files, _ = result
    files=json.loads(raw_files)
    return {"method":"complete_diff","observed_base":base,"file_count":count,"files":files,
            "hits":{p:v for p,v in files.items() if scope.target(p) and v["status"]!="removed"}}


def inspect_batch(mod, api, work, rows, scope):
    # If a selected proof, reduction or statement already exists on canonical main,
    # universal head presence cannot identify authorship. Inspect each PR's version-bound
    # complete diff in that cohort, including inherited files, deletions and rename sources.
    if scope.baseline["hits"]:
        for row in rows:
            try:evidence=file_fallback(api,row,scope)
            except Exception as exc:evidence={"method":"unresolved","reason":"Stable full PR diff unavailable: "+str(exc)[:1200]}
            yield row,evidence
        return
    by_sha = {}
    for row in rows:
        by_sha.setdefault(row["sha"], []).append(row)
    def read(shas, retry=True):
        try:
            api.timecheck()
            evidence = scan_git(mod, work, shas, scope)
        except Exception as exc:
            msg = str(exc)
            refused = any(s in msg.lower() for s in ("not our ref", "unadvertised object", "not valid"))
            transient=any(term in msg.lower() for term in ("timed out","timeout","connection reset","connection closed",
                          "early eof","http 502","http 503","http 504","error: 502","error: 503","error: 504",
                          "returned error: 502","returned error: 503","returned error: 504","temporary failure"))
            if retry and transient and not refused and time.monotonic()+15<api.end:
                time.sleep(1)
                yield from read(shas,False)
                return
            if refused and len(shas) > 1:
                mid = len(shas)//2
                yield from read(shas[:mid])
                yield from read(shas[mid:])
                return
            for sha in shas:
                for row in by_sha[sha]:
                    result = {"method": "unresolved", "reason": "Git: "+msg[:1500]}
                    if refused:
                        try:
                            result = file_fallback(api, row, scope)
                        except Exception as fallback_error:
                            result["reason"] += "; stable diff: "+str(fallback_error)[:1200]
                    yield row, result
            return
        for sha in shas:
            for row in by_sha[sha]:
                yield row, evidence[sha]
    yield from read(sorted(by_sha))


def validate(row, evidence, scope):
    if not isinstance(evidence, dict):
        raise ValueError("Invalid receipt evidence")
    method = evidence.get("method")
    if method == "unresolved":
        if not isinstance(evidence.get("reason"), str) or not evidence["reason"]:
            raise ValueError("Unresolved row lacks reason")
        return
    if not valid_oid(row["sha"]):
        raise ValueError("Coverage without a head pin")
    hits = evidence["hits"]
    if not isinstance(hits, dict) or any(not scope.target(p) for p in hits):
        raise ValueError("Hits outside six target paths")
    if method == "git_tree":
        if scope.baseline is not None and scope.baseline["hits"]:
            raise ValueError("A canonical filing already exists; a pinned changed-file list is required")
        dirs=evidence["directories"]
        if (not valid_oid(evidence["root"]) or not isinstance(dirs,dict) or set(dirs)!=set(DIRECTORIES) or
            any(oid is not None and not valid_oid(oid) for oid in dirs.values()) or
            any(dirs[p.split("/",1)[0]] is None for p in hits)):
            raise ValueError("Incomplete filing directories or invalid Git tree observation")
        for value in hits.values():
            if not isinstance(value,dict):
                raise ValueError("Malformed Git entry")
            if value["mode"] not in ("100644","100755","120000","160000","40000") or not valid_oid(value["object"]):
                raise ValueError("Invalid Git tree entry")
    elif method == "complete_diff":
        if not valid_oid(evidence["observed_base"]) or row["base"] not in (None,evidence["observed_base"]):
            raise ValueError("Unpinned stable diff")
        files, count = evidence["files"], evidence["file_count"]
        if not isinstance(files, dict) or type(count) is not int or not (0 < count < 3000) or count != len(files):
            raise ValueError("Incomplete PR file list")
        for name,v in files.items():
            if not isinstance(v,dict):
                raise ValueError("Malformed PR file entry")
            if not name or v["status"] not in ("added","modified","removed","renamed","copied","changed","unchanged") or not valid_oid(v["object"]):
                raise ValueError("Invalid complete-diff evidence")
            if v["status"] == "renamed" and not v.get("previous_filename"):
                raise ValueError("Rename lacks prior path")
        if hits != {p:v for p,v in files.items() if scope.target(p) and v["status"]!="removed"}:
            raise ValueError("Diff hits disagree with complete file list")
    else:
        raise ValueError("Unknown receipt method")


def pack_record(checksum, pin, observation, scope):
    payload = {**pin, "evidence": observation}
    return {**payload, "sha256": digest(canonical([SCHEMA,scope.sha256,checksum,payload]).encode())}


def worker(args, manifest):
    if not 0 <= args.index < args.shards:
        raise ValueError("Invalid shard index")
    rows = {pin:r for pin,r in sorted(manifest.items()) if pin[0]%args.shards==args.index}
    prepare_scope(args.scope,args.helper)
    args.out.mkdir(parents=True, exist_ok=True)
    dest = args.out / f"shard-{args.index}.jsonl"
    tally = Counter()
    with dest.open("x", buffering=1) as f:
        print(canonical(header(args.sha256,args.shards,args.index,args.request_meta,args.scope)),file=f)
        def save(pin, evidence):
            validate(pin,evidence,args.scope)
            tally[evidence["method"]] += 1
            print(canonical(pack_record(args.sha256,pin,evidence,args.scope)),file=f)
        remaining = []
        for pair,row in rows.items():
            if row["sha"] is None:
                save(row,{"method":"unresolved","reason":"Missing authoritative head pin"})
            else:
                remaining.append(row)
        if remaining:
            mod = load_helper(args.helper)
            with tempfile.TemporaryDirectory() as tmp:
                api = mod.Auditor(Path(tmp)/"api",args.minutes*60,args.chunk)
                try:
                    for offset in range(0,len(remaining),args.chunk):
                        group = remaining[offset:offset+args.chunk]
                        if time.monotonic()+3 >= api.end:
                            for row in group:
                                save(row,{"method":"unresolved","reason":"Shard time budget exhausted"})
                            continue
                        with tempfile.TemporaryDirectory(dir=tmp) as work:
                            mod.git(["init","--bare","-q"],cwd=work)
                            mod.git(["remote","add","origin",mod.REMOTE],cwd=work)
                            for row,evidence in inspect_batch(mod,api,work,group,args.scope):
                                save(row,evidence)
                        print(f"Shard {args.index}, emitted {sum(tally.values())}/{len(rows)}",flush=True)
                finally:
                    api.db.close()
    print(canonical({"shard":args.index,"observations":dict(tally)}))
    return 2 if tally["unresolved"] else 0


def aggregate(args, manifest):
    import gzip
    prepare_scope(args.scope,args.helper)
    files = {}
    errors = []
    for path in sorted(args.receipts.rglob("shard-*.jsonl")):
        ident = re.fullmatch(r"shard-(0|[1-9][0-9]*)\.jsonl",path.name)
        if not ident or int(ident[1]) >= args.shards:
            errors.append(f"Unexpected shard file {path.name}")
            continue
        files.setdefault(int(ident[1]),[]).append(path)
    rows = {}
    immutable = {}
    for index in range(args.shards):
        choices = files.get(index,[])
        if len(choices) != 1:
            errors.append(f"Shard {index}: {len(choices)} receipts; expected one")
            continue
        try:
            with choices[0].open() as f:
                if json.loads(next(f)) != header(args.sha256,args.shards,index,args.request_meta,args.scope):
                    raise ValueError("Wrong shard header or manifest digest")
                for line in f:
                    record = json.loads(line)
                    number = record["number"]
                    pair = number, record["sha"]
                    if type(number) is not int or pair not in manifest or number%args.shards != index:
                        raise ValueError(f"Unexpected PR number {number}")
                    if pair in rows:
                        raise ValueError(f"Duplicate PR/head {pair}")
                    pin, evidence = manifest[pair], record["evidence"]
                    validate(pin,evidence,args.scope)
                    if record != pack_record(args.sha256,pin,evidence,args.scope):
                        raise ValueError(f"PR {number} disagrees with manifest or row hash")
                    if evidence["method"] == "git_tree":
                        old = immutable.setdefault(pin["sha"],evidence)
                        if old != evidence:
                            raise ValueError(f"Conflicting evidence for head {pin['sha']}")
                    rows[pair] = record
        except (ValueError, KeyError, TypeError, StopIteration, OSError) as exc:
            errors.append(f"Shard {index}: {type(exc).__name__} {exc}")
    counts = Counter()
    target_hits = {args.scope.key(t):[] for t in args.scope.targets}
    tree_gap = []
    unresolved = []
    args.out.mkdir(parents=True, exist_ok=True)
    output = args.out/"union.jsonl.gz"
    with gzip.open(output,"xt") as f:
        for pair,pin in sorted(manifest.items()):
            number,head = pair
            rec = rows.get(pair)
            if rec is None:
                rec = pack_record(args.sha256,pin,{"method":"unresolved","reason":"Missing valid shard row"},args.scope)
            observation = rec["evidence"]
            method = observation["method"]
            counts[method] += 1
            if method == "unresolved":
                unresolved.append({"number":number,"sha":head,"reason":observation["reason"]})
            if method != "git_tree":
                tree_gap.append({"number":number,"sha":head})
            point = {"number":number,"sha":pin["sha"],"method":method}
            if method=="git_tree":
                for path,value in observation["hits"].items():
                    key=args.scope.key(args.scope.target(path))
                    target_hits[key].append({**point,"path":path,"criterion":args.scope.criterion(path),**value})
            elif method=="complete_diff":
                for name,entry in observation["files"].items():
                    for path in sorted(p for p in {name,entry.get("previous_filename")} if args.scope.target(p)):
                        key=args.scope.key(args.scope.target(path))
                        target_hits[key].append({**point,"path":name,"matched_path":path,
                                                 "criterion":args.scope.criterion(path),**entry})
            print(canonical(rec),file=f)
    report = {"schema":SCHEMA,"repository":REPO,"cohort":args.scope.describe(),"canonical_tree":args.scope.baseline,"manifest_sha256":args.sha256,"shards":args.shards,
              "producer":args.request_meta,"manifest_pairs":len(manifest),"distinct_prs":len({p[0] for p in manifest}),"valid_receipt_rows":len(rows),"methods":dict(counts),
              "errors":errors,"unresolved":unresolved,"tree_unverified_pins":tree_gap,"matches":target_hits,
              "manifest_tree_coverage_complete":not errors and not tree_gap,
              "full_tree_coverage_complete":not errors and not tree_gap,
              "filing_coverage_complete":not errors and not unresolved,
              "manifest_tree_or_complete_diff_coverage_complete":not errors and not unresolved,
              "no_candidate_path_observed_with_complete_pr_coverage":{
                  name:not errors and not unresolved and not observations for name,observations in target_hits.items()},
              "union_sha256":file_digest(output),
              "scope":"Only the supplied manifest and its immutable PR pins. Membership freshness, worker claims and unsubmitted team edits require separate evidence. Stable complete-diff rows cover every changed path and both rename names. An absent PR-path observation alone does not establish claim clearance."}
    (args.out/"summary.json").write_text(json.dumps(report,indent=1)+"\n")
    print(canonical({k:report[k] for k in ("manifest_pairs","distinct_prs","valid_receipt_rows","methods",
                                            "manifest_tree_coverage_complete","manifest_tree_or_complete_diff_coverage_complete")}))
    return 0 if report["manifest_tree_or_complete_diff_coverage_complete"] else 2


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("validate","worker","aggregate"))
    p.add_argument("--membership",required=True,type=Path)
    p.add_argument("--request",required=True,type=Path)
    p.add_argument("--sha256",help="Expected exact TSV digest from the resolver")
    p.add_argument("--out",type=Path)
    p.add_argument("--shards",type=int,default=10)
    p.add_argument("--index",type=int)
    p.add_argument("--receipts",type=Path)
    p.add_argument("--helper",type=Path,default=Path("research/math-fleet/workers/w67/preflight/pr_paths.py"))
    p.add_argument("--chunk",type=int,default=384)
    p.add_argument("--minutes",type=int,default=60)
    p.add_argument("--scope",type=Path,required=True)
    p.add_argument("--scope-sha256",required=True)
    args = p.parse_args()
    if not 1<=args.shards<=64 or not 1<=args.chunk<=384 or not 1<=args.minutes<=300:
        p.error("shards must be 1..64, chunk 1..384 and minutes 1..300")
    if (args.mode=="worker" and args.index is None) or (args.mode=="aggregate" and args.receipts is None):
        p.error("worker requires --index and aggregate requires --receipts")
    args.scope=Cohort(args.scope,args.scope_sha256)
    args.request_meta = source_request(args.request)
    manifest,args.sha256 = pin_manifest(args.membership,args.request_meta,args.sha256)
    if args.mode == "validate":
        print(args.sha256)
        return 0
    if args.out is None:
        p.error("worker and aggregate require --out")
    return worker(args,manifest) if args.mode=="worker" else aggregate(args,manifest)


if __name__ == "__main__":
    sys.exit(main())
