"""Refresh the successful sharded PR census and inspect only additional immutable PR/head pairs."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import gzip
import heapq
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from types import SimpleNamespace


def load(path):
    spec=importlib.util.spec_from_file_location("w67_pair_census",path)
    c=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c)
    return c


def utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def timestamp(value):
    if not isinstance(value,str) or not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ",value):
        raise ValueError("Expected UTC timestamp to the second")
    return datetime.fromisoformat(value.replace("Z","+00:00")).timestamp()


def restore(c,request,expected,producer):
    repo=os.environ["GITHUB_REPOSITORY"]
    if repo!="tharunekam/math-work":raise ValueError("Unexpected Actions repository")
    run,attempt=request["run"],request["attempt"]
    record=json.loads(subprocess.check_output(["gh","api",f"repos/{repo}/actions/runs/{run}/attempts/{attempt}"]))
    if (record.get("id")!=run or record.get("run_attempt")!=attempt or record.get("conclusion")!="success" or
        record.get("status")!="completed" or record.get("repository",{}).get("full_name")!=repo or
        record.get("path")!=".github/workflows/w67-census-members.yml" or record.get("head_branch")!="research/math-fleet/w67"):
        raise ValueError("Unexpected membership producer workflow, branch, run, or attempt")
    producer.mkdir(parents=True,exist_ok=False)
    subprocess.run(["gh","run","download",str(run),"-R",repo,"--name",f"w67-census-members-{run}-{attempt}",
                    "--dir",str(producer)],check=True)
    c.pin_manifest(producer,request,expected)


def tsv_rows(c,path,checksum):
    if c.file_digest(path)!=checksum:raise ValueError(f"TSV digest differs for {path.name}")
    previous=None
    with path.open("rb") as stream:
        for raw in stream:
            row=re.fullmatch(rb"([1-9][0-9]*)\t([0-9a-f]{40})\n",raw)
            if not row or not c.valid_oid(row[2].decode()):raise ValueError("Malformed pinned PR/head pair")
            pair=int(row[1]),row[2].decode()
            if previous is not None and previous>=pair:raise ValueError("Duplicate or out-of-order pair")
            previous=pair
            yield pair


def validated_union(c,directory,manifest,checksum,request,base,scope):
    notice=json.loads((directory/"summary.json").read_text());archive=directory/"union.jsonl.gz"
    if (notice.get("schema")!=c.SCHEMA or notice.get("repository")!=c.REPO or notice.get("producer")!=request or
        notice.get("cohort")!=scope.describe() or notice.get("canonical_tree")!=scope.baseline or
        notice.get("manifest_sha256")!=checksum or notice.get("manifest_pairs")!=len(manifest) or
        notice.get("union_sha256")!=c.file_digest(archive)):
        raise ValueError("Aggregated path receipt does not match its frozen membership and run")
    if base and (notice.get("filing_coverage_complete") is not True or notice.get("errors") or notice.get("unresolved") or
                 notice.get("shards")!=10 or notice.get("valid_receipt_rows")!=len(manifest)):
        raise ValueError("The ten-shard base did not certify every filing")
    with gzip.open(archive,"rt") as stream:
        for pair,line in zip(sorted(manifest),stream,strict=True):
            record=json.loads(line);pin=manifest[pair];evidence=record["evidence"]
            c.validate(pin,evidence,scope)
            if record!=c.pack_record(checksum,pin,evidence,scope):
                raise ValueError(f"Union record or immutable pin disagrees for PR {pair[0]}")
            if base and evidence["method"] not in {"git_tree","complete_diff"}:
                raise ValueError(f"Base marked successful but lacks usable filing evidence for {pair}")
            yield pair,"base" if base else "tail",evidence


def verify(c,*,request,producer,base_union,tail,expected,cutoff,out,helper,scope,minutes=80):
    out.mkdir(parents=True,exist_ok=True)
    c.prepare_scope(scope,helper)
    manifest,_=c.pin_manifest(producer,request,expected)
    base_summary=json.loads((producer/"summary.json").read_text())
    change=json.loads((tail/"summary.json").read_text())
    parent={"heads_sha256":expected,"sqlite_sha256":c.file_digest(producer/"census.sqlite"),
            "summary_sha256":c.file_digest(producer/"summary.json"),"pairs":len(manifest)}
    if (change.get("repository")!=c.REPO or change.get("schema")!="w67-fast-census-tail-v1" or
        change.get("horizon")!=cutoff or change.get("after_exclusive")!=base_summary["horizon"] or
        timestamp(cutoff)<=timestamp(change["after_exclusive"]) or change.get("parent")!=parent):
        raise ValueError("Tail membership does not extend the requested parent through the job cutoff")
    delta_digest=change["delta_heads_sha256"];total_digest=change["heads_sha256"]
    delta={p:{"number":p[0],"sha":p[1],"base":None} for p in tsv_rows(c,tail/"delta-heads.tsv",delta_digest)}
    if any(p in manifest for p in delta):raise ValueError("Tail would rescan a previously covered pair")
    combined=heapq.merge(sorted(manifest),sorted(delta))
    for claimed,reconstructed in zip(tsv_rows(c,tail/"heads.tsv",total_digest),combined,strict=True):
        if claimed!=reconstructed:raise ValueError("Combined membership is not exactly parent plus delta")
    if change.get("additional_pr_head_pairs")!=len(delta) or change.get("unique_pr_head_pairs")!=len(manifest)+len(delta):
        raise ValueError("Tail counts disagree with certified manifests")
    # Even an empty delta produces a verified header and zero-row archive with the normal scanner.
    receipts=out/"delta-worker";delta_result=out/"delta-result"
    args=SimpleNamespace(shards=1,index=0,scope=scope,out=receipts,sha256=delta_digest,
                         request_meta=request,minutes=minutes,chunk=384,helper=helper,receipts=receipts)
    problems=[]
    try:c.worker(args,delta)
    except Exception as exc:problems.append("Delta worker: "+str(exc))
    args.out=delta_result
    c.aggregate(args,delta)
    scan=json.loads((delta_result/"summary.json").read_text());problems.extend(scan["errors"])
    counts=Counter();gaps=[];unknown=[]
    targets={scope.key(t):{"target_id":t,"tree_hits":[],"changed_file_hits":[]} for t in scope.targets}
    seen_prs=set();checked_trees={};origin_counts=Counter()
    archive=out/"union.jsonl.gz";tmp=out/"union.jsonl.gz.tmp"
    streams=(validated_union(c,base_union,manifest,expected,request,True,scope),
             validated_union(c,delta_result,delta,delta_digest,request,False,scope))
    with gzip.open(tmp,"xt",compresslevel=4) as stream:
        for pair,origin,evidence in heapq.merge(*streams,key=lambda item:item[0]):
            n,head=pair;seen_prs.add(n);origin_counts[origin]+=1
            pin={"number":n,"sha":head,"base":None};method=evidence["method"];counts[method]+=1
            point={"number":n,"sha":head,"origin":origin}
            if method=="git_tree":
                identity=c.digest(c.canonical(evidence).encode())
                if checked_trees.setdefault(head,identity)!=identity:raise ValueError("Same immutable SHA has conflicting Git trees")
                for target,entry in evidence["hits"].items():
                    key=scope.key(scope.target(target))
                    targets[key]["tree_hits"].append({**point,"path":target,"criterion":scope.criterion(target),**entry})
            else:
                gap={**point,"method":method}
                if method=="unresolved":
                    gap["reason"]=evidence["reason"];unknown.append(gap)
                else:
                    for path,file in evidence["files"].items():
                        for matched in sorted(p for p in {path,file.get("previous_filename")} if scope.target(p)):
                            key=scope.key(scope.target(matched))
                            targets[key]["changed_file_hits"].append({**point,"path":path,"matched_path":matched,
                                                                    "criterion":scope.criterion(matched),**file})
                gaps.append(gap)
            print(c.canonical(c.pack_record(total_digest,pin,evidence,scope)),file=stream)
    tmp.replace(archive)
    new_gaps=[r for r in gaps if r["origin"]=="tail"];new_unknown=[r for r in unknown if r["origin"]=="tail"]
    windows=change.get("coverage") or {}
    expected_phases={"created_delta","updated_delta","merged_delta","changed"}
    windows_complete=(set(windows)==expected_phases and all(isinstance(w,dict) and w.get("complete") is True and
                      w.get("incomplete_windows")==[] for w in windows.values()))
    members_complete=(change.get("coverage_complete") is True and change.get("unresolved_prs")==[]
                      and not change.get("error") and windows_complete)
    filing_complete=bool(members_complete and not unknown and not problems)
    full_trees=bool(filing_complete and not gaps)
    for item in targets.values():
        item["base_tree_hits"]=sum(r["origin"]=="base" for r in item["tree_hits"])
        item["new_tree_hits"]=len(item["tree_hits"])-item["base_tree_hits"]
        item["new_tree_gap_count"]=len(new_gaps);item["new_unresolved_count"]=len(new_unknown)
    job_end=utc()
    result={"schema":"w67-combined-dynamic-tail-paths-v2","repository":c.REPO,
            "cohort":scope.describe(),"canonical_tree":scope.baseline,"producer":request,"base_heads_sha256":expected,
            "delta_heads_sha256":delta_digest,"heads_sha256":total_digest,"union_sha256":c.file_digest(archive),
            "base_union_sha256":c.file_digest(base_union/"union.jsonl.gz"),"delta_union_sha256":scan["union_sha256"],
            "parent_horizon":change["after_exclusive"],"cutoff":cutoff,"finished_at":job_end,
            "elapsed_since_job_cutoff_seconds":int(timestamp(job_end)-timestamp(cutoff)),
            "refreshed_interval_seconds":int(timestamp(cutoff)-timestamp(change["after_exclusive"])),
            "base_pairs":len(manifest),"delta_pairs":len(delta),"total_pairs":sum(origin_counts.values()),
            "distinct_prs":len(seen_prs),"methods":dict(counts),"errors":problems,
            "indexed_membership_complete":members_complete,"membership_unresolved_prs":change.get("unresolved_prs",[]),
            "membership_error":change.get("error"),"membership_windows":change.get("coverage"),
            "tree_gaps":gaps,"new_tree_gaps":new_gaps,"unresolved":unknown,"new_unresolved":new_unknown,"targets":targets,
            "complete":filing_complete,"filing_coverage_complete":filing_complete,"full_tree_coverage_complete":full_trees,
            "tree_or_complete_changed_file_list_coverage":filing_complete,
            "limits":change.get("limits","")+" Git-tree hits describe an entry at its immutable head. Complete-diff "
                     "evidence describes only changed paths, including removals and either name of a rename. Each "
                     "listed tree gap applies to every candidate. Filing coverage accepts a complete stable head/base-bound list of changed files; full-tree coverage requires an immutable Git tree. Both coverage verdicts allow target hits."}
    (out/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    here=Path(__file__).resolve().parent
    p.add_argument("--request",type=Path,required=True);p.add_argument("--sha256",required=True)
    p.add_argument("--base-union",type=Path,required=True);p.add_argument("--out",type=Path,required=True)
    p.add_argument("--producer",type=Path,required=True);p.add_argument("--tail",type=Path,required=True)
    p.add_argument("--until",required=True);p.add_argument("--restore",action="store_true")
    p.add_argument("--scope",type=Path,required=True);p.add_argument("--scope-sha256",required=True)
    p.add_argument("--helper",type=Path,default=here.parent/"pr_paths.py")
    p.add_argument("--members-minutes",type=int,default=45);p.add_argument("--paths-minutes",type=int,default=80)
    args=p.parse_args()
    if (timestamp(args.until)>time.time() or not re.fullmatch("[0-9a-f]{64}",args.sha256) or
        not 1<=args.members_minutes<=120 or not 1<=args.paths_minutes<=150):
        p.error("Invalid cutoff, digest or time budget")
    args.out.mkdir(parents=True,exist_ok=True)
    try:
        c=load(here/"census.py")
        # Use exactly the same parent-mode semantics and receipt validator for
        # the fresh delta and the recovered base union.
        load(here/"repair_47483022840.py").install(c)
        req=c.source_request(args.request);scope=c.Cohort(args.scope,args.scope_sha256)
        if args.restore:restore(c,req,args.sha256,args.producer)
        else:c.pin_manifest(args.producer,req,args.sha256)
        result=subprocess.run([sys.executable,"-I",str(here/"pr_census_tail.py"),"--base",str(args.producer),
            "--base-heads-sha256",args.sha256,"--state",str(args.tail),"--until",args.until,"--minutes",str(args.members_minutes)])
        if result.returncode not in (0,2):raise RuntimeError(f"Tail membership process exited {result.returncode}")
        final=verify(c,request=req,producer=args.producer,base_union=args.base_union,tail=args.tail,
                     expected=args.sha256,cutoff=args.until,out=args.out,helper=args.helper,scope=scope,minutes=args.paths_minutes)
        if result.returncode and final["complete"]:raise RuntimeError("Tail process status contradicts its receipt")
        print(c.canonical({k:final[k] for k in ("filing_coverage_complete","full_tree_coverage_complete","cutoff","base_pairs","delta_pairs","methods","elapsed_since_job_cutoff_seconds")}))
        return 0 if final["complete"] else 2
    except Exception as exc:
        failure={"complete":False,"filing_coverage_complete":False,"full_tree_coverage_complete":False,"repository":"lefttosolve2/open-math-agents","cutoff":args.until,"finished_at":utc(),
                 "elapsed_since_job_cutoff_seconds":max(0,int(time.time()-timestamp(args.until))),
                 "error":f"{type(exc).__name__}: {exc}"}
        (args.out/"summary.json").write_text(json.dumps(failure,indent=2)+"\n")
        print(json.dumps(failure),file=sys.stderr)
        return 2


if __name__=="__main__":
    sys.exit(main())
