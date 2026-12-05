"""Inspect six fixed Git paths across disjoint shards of a SHA256-pinned PR manifest."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sqlite3
import sys
import tempfile
import time

REPO = "lefttosolve2/open-math-agents"
NAMES = sorted([
    "Erdos32.erdos_32.lean", "Erdos78.erdos_78.lean", "Erdos89.erdos_89.lean",
    "Erdos713.erdos_713.parts.i.lean", "Erdos713.erdos_713.parts.ii.lean", "Erdos1029.erdos_1029.lean",
])
PATHS = {"proofs/" + name for name in NAMES}
HELPER_SHA = "ae983842a436313f093c446bde3a84c04d45c4672ec040c2828d880be3e8e617"
SCHEMA = "w67-six-path-census-pairs-v2"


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


def header(checksum, shards, index, request):
    return {"schema": SCHEMA, "repository": REPO, "paths": sorted(PATHS), "manifest_sha256": checksum,
            "shards": shards, "shard": index, "producer":request}


def load_helper(path):
    if file_digest(path) != HELPER_SHA:
        raise ValueError("Unexpected Git/REST helper revision")
    spec = importlib.util.spec_from_file_location("w67_preflight_support", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if mod.REPO != REPO or sorted(n.decode() for n in mod.NAMES) != NAMES:
        raise ValueError("Preflight scope mismatch")
    return mod


def scan_git(mod, work, shas):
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
            mode, oid = mod.tree_entries(reader, root, {b"proofs"}).get(b"proofs", (None,None))
            if mode not in (None, b"40000"):
                raise ValueError("Unexpected proofs directory mode")
            dirs[root] = oid
    tree_oids = sorted(set(dirs.values()) - {None})
    trees = {None: {}}
    if tree_oids:
        mod.fetch(work, tree_oids, "tree:0")
        with VerifiedReader(work) as reader:
            for oid in tree_oids:
                matches = mod.tree_entries(reader, oid, mod.NAMES)
                trees[oid] = {"proofs/"+n.decode(): {"mode": mode.decode(), "object": child}
                              for n, (mode, child) in matches.items()}
    return {sha: {"method": "git_tree", "root": root, "proofs": dirs[root], "hits": trees[dirs[root]]}
            for sha, root in roots.items()}


def file_fallback(api, row):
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
    count, files, hits = result
    return {"method": "complete_diff", "observed_base": base, "file_count": count,
            "files": json.loads(files), "hits": json.loads(hits)}


def inspect_batch(mod, api, work, rows):
    by_sha = {}
    for row in rows:
        by_sha.setdefault(row["sha"], []).append(row)
    def read(shas):
        try:
            api.timecheck()
            evidence = scan_git(mod, work, shas)
        except Exception as exc:
            msg = str(exc)
            refused = any(s in msg.lower() for s in ("not our ref", "unadvertised object", "not valid"))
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
                            result = file_fallback(api, row)
                        except Exception as fallback_error:
                            result["reason"] += "; stable diff: "+str(fallback_error)[:1200]
                    yield row, result
            return
        for sha in shas:
            for row in by_sha[sha]:
                yield row, evidence[sha]
    yield from read(sorted(by_sha))


def seed_rows(seed, checksum, manifest):
    if file_digest(seed) != checksum:
        raise ValueError("Seed receipt SHA256 mismatch")
    db = sqlite3.connect(seed.resolve().as_uri()+"?mode=ro&immutable=1", uri=True)
    try:
        config = dict(db.execute("SELECT k,v FROM config"))
        if config["repo"] != REPO or json.loads(config["names"]) != NAMES:
            raise ValueError("Seed checks different repository or paths")
        found = {}
        sql = """SELECT h.number,h.sha,c.root,c.proofs,t.hits,r.sha256 FROM heads h
                 JOIN checked c USING(sha) LEFT JOIN trees t ON t.oid=c.proofs
                 JOIN row_hashes r ON r.number=h.number"""
        for n, sha, root, tree, hits_json, signed_hash in db.execute(sql):
            if (n,sha) not in manifest:
                continue
            if tree and hits_json is None:
                raise ValueError("Missing seed tree")
            hits = json.loads(hits_json or "{}")
            if digest(canonical([n,sha,root,tree,NAMES,hits]).encode()) != signed_hash:
                raise ValueError("Invalid seed row digest")
            found[n,sha] = {"method": "git_tree", "root": root, "proofs": tree, "hits": hits}
        return found
    finally:
        db.close()


def validate(row, evidence):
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
    if not isinstance(hits, dict) or set(hits)-PATHS:
        raise ValueError("Hits outside six target paths")
    if method == "git_tree":
        if (not valid_oid(evidence["root"]) or
                (evidence["proofs"] is not None and not valid_oid(evidence["proofs"])) or
                (evidence["proofs"] is None and hits)):
            raise ValueError("Invalid Git tree evidence")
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
        if hits != {p:v for p,v in files.items() if p in PATHS and v["status"]!="removed"}:
            raise ValueError("Diff hits disagree with complete file list")
    else:
        raise ValueError("Unknown receipt method")


def pack_record(checksum, pin, observation):
    payload = {**pin, "evidence": observation}
    return {**payload, "sha256": digest(canonical([checksum,payload]).encode())}


def worker(args, manifest):
    if not 0 <= args.index < args.shards:
        raise ValueError("Invalid shard index")
    rows = {pin:r for pin,r in sorted(manifest.items()) if pin[0]%args.shards==args.index}
    if bool(args.seed) != bool(args.seed_sha256):
        raise ValueError("The optional trusted seed requires its recorded SHA256")
    seed = seed_rows(args.seed,args.seed_sha256,rows) if args.seed else {}
    args.out.mkdir(parents=True, exist_ok=True)
    dest = args.out / f"shard-{args.index}.jsonl"
    tally = Counter()
    with dest.open("x", buffering=1) as f:
        print(canonical(header(args.sha256,args.shards,args.index,args.request_meta)),file=f)
        def save(pin, evidence):
            validate(pin,evidence)
            tally[evidence["method"]] += 1
            print(canonical(pack_record(args.sha256,pin,evidence)),file=f)
        remaining = []
        for pair,row in rows.items():
            if row["sha"] is None:
                save(row,{"method":"unresolved","reason":"Missing authoritative head pin"})
            elif pair in seed:
                save(row,seed[pair])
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
                            for row,evidence in inspect_batch(mod,api,work,group):
                                save(row,evidence)
                        print(f"Shard {args.index}, emitted {sum(tally.values())}/{len(rows)}",flush=True)
                finally:
                    api.db.close()
    print(canonical({"shard":args.index,"observations":dict(tally)}))
    return 2 if tally["unresolved"] else 0


def aggregate(args, manifest):
    import gzip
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
                if json.loads(next(f)) != header(args.sha256,args.shards,index,args.request_meta):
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
                    validate(pin,evidence)
                    if record != pack_record(args.sha256,pin,evidence):
                        raise ValueError(f"PR {number} disagrees with manifest or row hash")
                    if evidence["method"] == "git_tree":
                        old = immutable.setdefault(pin["sha"],evidence)
                        if old != evidence:
                            raise ValueError(f"Conflicting evidence for head {pin['sha']}")
                    rows[pair] = record
        except (ValueError, KeyError, TypeError, StopIteration, OSError) as exc:
            errors.append(f"Shard {index}: {type(exc).__name__} {exc}")
    counts = Counter()
    target_hits = {name:[] for name in sorted(PATHS)}
    tree_gap = []
    unresolved = []
    args.out.mkdir(parents=True, exist_ok=True)
    output = args.out/"union.jsonl.gz"
    with gzip.open(output,"xt") as f:
        for pair,pin in sorted(manifest.items()):
            number,head = pair
            rec = rows.get(pair)
            if rec is None:
                rec = pack_record(args.sha256,pin,{"method":"unresolved","reason":"Missing valid shard row"})
            observation = rec["evidence"]
            method = observation["method"]
            counts[method] += 1
            if method == "unresolved":
                unresolved.append({"number":number,"sha":head,"reason":observation["reason"]})
            if method != "git_tree":
                tree_gap.append({"number":number,"sha":head})
            for path in observation.get("hits",{}):
                target_hits[path].append({"number":number,"sha":pin["sha"],"method":method})
            print(canonical(rec),file=f)
    report = {"schema":SCHEMA,"repository":REPO,"manifest_sha256":args.sha256,"shards":args.shards,
              "producer":args.request_meta,"manifest_pairs":len(manifest),"distinct_prs":len({p[0] for p in manifest}),"valid_receipt_rows":len(rows),"methods":dict(counts),
              "errors":errors,"unresolved":unresolved,"tree_unverified_pins":tree_gap,"matches":target_hits,
              "manifest_tree_coverage_complete":not errors and not tree_gap,
              "manifest_tree_or_complete_diff_coverage_complete":not errors and not unresolved,
              "union_sha256":file_digest(output),
              "scope":"Only the supplied manifest and its immutable PR pins. Membership completeness and freshness require separate evidence. Complete-diff rows establish changed paths; they do not inspect inherited tree entries."}
    (args.out/"summary.json").write_text(json.dumps(report,indent=1)+"\n")
    print(canonical({k:report[k] for k in ("manifest_pairs","distinct_prs","valid_receipt_rows","methods",
                                            "manifest_tree_coverage_complete","manifest_tree_or_complete_diff_coverage_complete")}))
    # The optional stable-diff path preserves filing evidence while leaving exact tree gaps visible.
    return 0 if report["manifest_tree_coverage_complete"] else 2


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
    p.add_argument("--seed",type=Path)
    p.add_argument("--seed-sha256")
    args = p.parse_args()
    if not 1<=args.shards<=64 or not 1<=args.chunk<=384 or not 1<=args.minutes<=300:
        p.error("shards must be 1..64, chunk 1..384 and minutes 1..300")
    if (args.mode=="worker" and args.index is None) or (args.mode=="aggregate" and args.receipts is None):
        p.error("worker requires --index and aggregate requires --receipts")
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
