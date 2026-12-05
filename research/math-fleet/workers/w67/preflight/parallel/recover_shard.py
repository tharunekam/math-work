"""Resume one original PR/head partition using previously uploaded verified shard rows."""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent


def read_receipt(c,path,manifest,scope,expected_header):
    """Fail closed on a different header. A final partial line is normal after interruption."""
    good={};unresolved={};bad=set();seen=set();damaged=Counter()
    with path.open("rb") as f:
        if json.loads(f.readline())!=expected_header:raise ValueError("Source shard header differs from the frozen request")
        for line in f:
            if not line.endswith(b"\n"):
                damaged["truncated_final_row"]+=1
                break
            try:row=json.loads(line)
            except (ValueError,UnicodeError) as exc:raise ValueError("Malformed interior source row") from exc
            number=row.get("number") if isinstance(row,dict) else None
            head=row.get("sha") if isinstance(row,dict) else None
            if type(number) is not int or not c.valid_oid(head) or (number,head) not in manifest:
                raise ValueError("Source contains a different partition or unknown PR/head")
            pair=number,head
            if pair in seen:
                damaged["duplicated_pair"]+=1;bad.add(pair);continue
            seen.add(pair);pin=manifest[pair]
            try:
                ev=row["evidence"];c.validate(pin,ev,scope)
                if row!=c.pack_record(expected_header["manifest_sha256"],pin,ev,scope):raise ValueError("Wrong row digest")
            except (ValueError,KeyError,TypeError):
                damaged["invalid_evidence_or_digest"]+=1;bad.add(pair);continue
            if ev["method"]=="unresolved":unresolved[pair]=ev["reason"]
            else:good[pair]=row
    for pair in bad:
        good.pop(pair,None);unresolved.pop(pair,None)
    return good,unresolved,dict(damaged)


def recover(c,args,manifest):
    c.prepare_scope(args.scope,args.helper)
    original={p:r for p,r in manifest.items() if p[0]%args.shards==args.index}
    header=c.header(args.sha256,args.shards,args.index,args.request_meta,args.scope)
    old={};old_unknown={};issues={}
    if args.prior:
        if c.file_digest(args.prior)!=args.prior_sha256:raise ValueError("Source shard checksum mismatch")
        old,old_unknown,issues=read_receipt(c,args.prior,original,args.scope,header)
    needed={p:r for p,r in original.items() if p not in old}
    args.out.mkdir(parents=True,exist_ok=True)
    dest=args.out/f"shard-{args.index}.jsonl";summary_path=args.out/f"recovery-{args.index}.json"
    if dest.exists() or summary_path.exists():raise ValueError("Recovery output for this partition already exists")
    new={};unknown={};fault=None
    request_manifest=args.out/f"rescan-{args.index}.tsv"
    with request_manifest.open("x") as f:
        for n,h in sorted(needed):f.write(f"{n}\t{h}\n")
    if needed:
        with tempfile.TemporaryDirectory(dir=args.out) as tmp:
            options=SimpleNamespace(**{**vars(args),"out":Path(tmp)})
            try:c.worker(options,needed)
            except Exception as exc:fault=type(exc).__name__+": "+str(exc)
            result=Path(tmp)/dest.name
            if result.exists():
                new,unknown,dropped=read_receipt(c,result,needed,args.scope,header)
                if dropped:issues["rescan"]=dropped
    methods=Counter();gaps=[]
    with tempfile.NamedTemporaryFile(mode="w",dir=args.out,delete=False) as f:
        print(c.canonical(header),file=f)
        for pair,pin in sorted(original.items()):
            row=old.get(pair) or new.get(pair)
            if row is None:
                reason=unknown.get(pair) or fault or old_unknown.get(pair) or "No valid new verification record"
                row=c.pack_record(args.sha256,pin,{"method":"unresolved","reason":reason},args.scope)
                gaps.append({"number":pair[0],"sha":pair[1],"reason":reason})
            methods[row["evidence"]["method"]]+=1;print(c.canonical(row),file=f)
        temp=Path(f.name)
    temp.replace(dest)
    summary={"schema":"w67-same-partition-recovery-v1","partition":args.index,"shards":args.shards,
             "producer":args.request_meta,"scope":args.scope.describe(),"manifest_sha256":args.sha256,
             "source_shard_sha256":args.prior_sha256,"source_rows_discarded":issues,"original_pairs":len(original),
             "reused_verified_pairs":len(old),"submitted_to_checker":len(needed),"new_verified_pairs":len(new),
             "rescan_pairs_sha256":c.file_digest(request_manifest),"restored_shard_sha256":c.file_digest(dest),
             "methods":dict(methods),"unresolved":gaps,"checker_exception":fault,
             "filing_rows_complete":not gaps and not fault,"full_tree_rows_complete":not gaps and not fault and not methods["complete_diff"]}
    summary_path.write_text(json.dumps(summary,indent=2)+"\n")
    return summary


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--membership",type=Path,required=True);p.add_argument("--request",type=Path,required=True)
    p.add_argument("--sha256",required=True);p.add_argument("--scope",type=Path,required=True);p.add_argument("--scope-sha256",required=True)
    p.add_argument("--helper",type=Path,default=HERE.parent/"pr_paths.py");p.add_argument("--out",type=Path,required=True)
    p.add_argument("--index",type=int,required=True);p.add_argument("--shards",type=int,default=10)
    p.add_argument("--prior",type=Path);p.add_argument("--prior-sha256")
    p.add_argument("--minutes",type=int,default=80);p.add_argument("--chunk",type=int,default=384)
    args=p.parse_args()
    if bool(args.prior)!=bool(args.prior_sha256) or args.shards!=10 or not 0<=args.index<10 or not 1<=args.minutes<=300 or not 1<=args.chunk<=384:
        p.error("Use an original ten-way shard, supported time/chunk limits, and a source checksum with --prior")
    spec=importlib.util.spec_from_file_location("w67_recovery_census",HERE/"census.py")
    c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
    args.scope=c.Cohort(args.scope,args.scope_sha256);args.request_meta=c.source_request(args.request)
    manifest,args.sha256=c.pin_manifest(args.membership,args.request_meta,args.sha256)
    report=recover(c,args,manifest)
    print(json.dumps({k:report[k] for k in ("partition","reused_verified_pairs","submitted_to_checker","new_verified_pairs","filing_rows_complete")}))
    return 0 if report["filing_rows_complete"] else 2


if __name__=="__main__":
    sys.exit(main())
