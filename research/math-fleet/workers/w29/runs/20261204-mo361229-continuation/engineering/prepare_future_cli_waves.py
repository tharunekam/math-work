"""Prepare future W29 publisher inputs from immutable stock receipts without updating any ref."""
import argparse
import base64
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from zipfile import ZipFile

RUN = "research/math-fleet/workers/w29/runs/20261204-mo361229-continuation"
CANDIDATES = RUN + "/reduction-candidate"
ARCHIVES = RUN + "/receipts/official-registration"
VERDICTS = RUN + "/clean-submission/official-verdicts"
WORKER = RUN.split("/runs/")[0]
SOURCE_BRANCH = "research/math-fleet/w29"


def git(repo, *args, data=None, env=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data, env=env)


def show(repo, rev, path):
    return git(repo, "show", f"{rev}:{path}")


def sha(data):
    return sha256(data).hexdigest()


def check(value, reason):
    if not value:
        raise ValueError(reason)


def saved(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def immutable_inputs(args):
    args.worker_revision = git(args.repo, "rev-parse", args.worker_revision + "^{commit}").decode().strip()
    args.publisher_revision = git(args.repo, "rev-parse", args.publisher_revision + "^{commit}").decode().strip()
    check(args.worker_revision != args.publisher_revision, "Worker and publisher revisions must be distinct")
    return json.loads(show(args.repo, args.worker_revision, CANDIDATES + "/filing-layout.json"))


def registered(args, layout):
    """Run the registered-family verifier on exact candidate, statement and stock receipt inputs."""
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        members = [CANDIDATES + "/filing-layout.json",
                   *[CANDIDATES + "/" + r["source"] for r in layout["files"]],
                   *git(args.repo,"ls-tree","-r","--name-only",args.worker_revision,ARCHIVES).decode().splitlines(),
                   RUN + "/engineering/verify_registered_family.py", WORKER + "/verification-official-tree/driver.py"]
        for member in members:
            if member.startswith(ARCHIVES + "/") and member.count("/") == ARCHIVES.count("/") + 1 and not member.endswith("fourteen-file-static-lint.json"):
                continue
            saved(base / member, show(args.repo, args.worker_revision, member))
        proc = subprocess.check_output([sys.executable, "-I", str(base / RUN / "engineering/verify_registered_family.py")])
    evidence = json.loads(proc)
    return evidence["accepted"]


def rows_for_wave(args, layout, evidence, wave):
    rows = [r for r in layout["files"] if r["wave"] == wave]
    missing = [r["upstream_path"] for r in rows if r["upstream_path"] not in evidence]
    if missing:
        return None, missing
    records=[]
    for row in rows:
        path = row["upstream_path"]
        info = evidence[path]
        source_path = CANDIDATES + "/" + row["source"]
        source = show(args.repo, args.worker_revision, source_path)
        envelope_path = RUN + "/" + info["receipt"]
        env = json.loads(show(args.repo,args.worker_revision,envelope_path))
        payload = base64.b64decode(env["receipt_zip_base64"],validate=True)
        check(sha(payload) == env["inner_sha256"], "Full stock archive changed: " + path)
        with ZipFile(BytesIO(payload)) as z:
            filelist=z.namelist()
            manifest=dict(line.decode().split("  ",1)[::-1] for line in z.read("SHA256SUMS").splitlines())
            check(len(filelist) == len(set(filelist)) and set(manifest)==set(filelist)-{"SHA256SUMS"} and
                  all(sha(z.read(name))==v for name,v in manifest.items()), "Invalid original stock archive: " + path)
            raw=z.read("verdict.json")
            decision=json.loads(raw)
            check(z.read("inputs/"+path)==source and sha(source)==row["sha256"]==info["source_sha256"] and
                  decision["file"]==path and decision["verdict"]=="accepted", "Source or raw verdict mismatch: " + path)
        record={"path":path,"source":source,"verdict":raw,"source_path":source_path,
                "source_blob":git(args.repo,"rev-parse",args.worker_revision+":"+source_path).decode().strip(),
                "receipt_path":VERDICTS+"/"+Path(path).stem+".json","prerequisite":decision["prerequisite"],
                "bindings":{"envelope_path":envelope_path,"run_url":env["run_url"],"stock_receipt_zip_sha256":sha(payload),
                            "stock_artifact_sha256":env["official_artifact_sha256"],"original_verdict_sha256":sha(raw),
                            "submitted_lean_sha256":sha(source),"original_verdict_member":"verdict.json"}}
        records.append(record)
    return records, []


def group_rows(records):
    paired = []
    used = set()
    for r in records:
        if not r["path"].startswith("reductions/"):
            continue
        children=[s["path"] for s in records if s["prerequisite"]==r["path"] and s["path"] not in used]
        if children:
            group=[r["path"],children[0]]
            used.update(group)
            paired.append(group)
    return paired


def rehearse(args, layout, wave, rows, accepted_family):
    args.upstream_revision=git(args.upstream_repo,"rev-parse",args.upstream_revision+"^{commit}").decode().strip()
    index_paths = git(args.upstream_repo,"ls-tree","-r",args.upstream_revision,"--","statements","reductions","proofs").decode().splitlines()
    allpaths={line.split("\t",1)[1]:line.split("\t",1)[0].rsplit(" ",1)[1] for line in index_paths}
    root=layout["root_statement"]
    check(allpaths[root]==layout["root_statement_git_blob"],"Original statement differs on the observed upstream")
    registration={row["upstream_path"]:row for row in layout["files"]}
    future = {r["prerequisite"] for r in rows} - {r["path"] for r in rows}
    expected={}
    for path in sorted(future):
        if path==root:
            expected[path]=layout["root_statement_git_blob"]
        else:
            expected[path]=git(args.repo,"rev-parse",args.worker_revision+":"+CANDIDATES+"/"+registration[path]["source"]).decode().strip()
        if path in allpaths:
            check(allpaths[path]==expected[path], "Present upstream prerequisite has unexpected content: "+path)
    targets={r["path"] for r in rows}
    pairs=group_rows(rows)
    members={m:p for p in pairs for m in p}
    req=[];sources={};bindings={}
    raw_code=show(args.repo,args.publisher_revision,"tools/oma_publish.py")
    with tempfile.TemporaryDirectory() as tmp:
        temp=Path(tmp); publisher=temp/"oma_publish.py";publisher.write_bytes(raw_code)
        cli=runpy.run_path(str(publisher))
        manifest_path=cli["READY"];dest=str(Path(manifest_path).parent)
        manifest=json.loads(show(args.repo,args.publisher_revision,manifest_path))
        basefiles={e["path"] for e in manifest["files"]}
        check(not targets.intersection(basefiles), "One of these targets is already in the publisher queue; reconcile first")
        env=dict(os.environ,GIT_INDEX_FILE=str(temp/"index"))
        git(args.repo,"read-tree",args.publisher_revision,env=env)
        for r in rows:
            path=r["path"];a_src=dest+"/"+path;a_req=dest+"/receipts/"+Path(path).stem+".json"
            stored=show(args.repo,args.worker_revision,r["receipt_path"])
            check(stored==r["verdict"],"Raw verdict must first be preserved on W29: "+path)
            entry={"path":path,"source":a_src,"receipt":a_req,"sha256":sha(r["source"]),"receipt_sha256":sha(stored),
                   "kind":"new "+("reduction" if path.startswith("reductions/") else "proof"),
                   "source_branch":SOURCE_BRANCH,"source_commit":args.worker_revision,
                   "source_path":r["source_path"],"blob":r["source_blob"]}
            req.append(entry)
            sources.update({a_src:r["source_path"],a_req:r["receipt_path"]})
            bindings[path]=r["bindings"]|{"prerequisite_path":r["prerequisite"]}
            for to,fr in ((a_src,r["source_path"]),(a_req,r["receipt_path"])):
                oid=git(args.repo,"rev-parse",args.worker_revision+":"+fr).decode().strip()
                git(args.repo,"update-index","--add","--cacheinfo","100644",oid,to,env=env)
        manifest["files"].extend(req)
        manifest.setdefault("paired_submissions",[]).extend(pairs)
        h=git(args.repo,"hash-object","-w","--stdin",data=json_bytes(manifest)).decode().strip()
        git(args.repo,"update-index","--cacheinfo","100644",h,manifest_path,env=env)
        tree=git(args.repo,"write-tree","--missing-ok",env=env).decode().strip()
        records={}
        for e in req:
            row=cli["archive_candidate"](args.repo,tree,dest,e["path"],e["source"],e["sha256"],e["receipt"],e["receipt_sha256"])
            check(row["prerequisite_path"]==bindings[row["path"]]["prerequisite_path"],"Publisher prerequisite mismatch")
            if row["path"] in members:
                row["paired_paths"]=members[row["path"]]
            records[row["path"]]=row
        current=[r["path"] for r in cli["check_inputs"](records.values(),set(allpaths))]
        projected=[r["path"] for r in cli["check_inputs"](records.values(),set(allpaths)|set(expected))]
        check(set(projected)==targets and len(projected)==len(targets),"Current publisher cannot stage the complete wave when parents land")
        missing={path:oid for path,oid in expected.items() if path not in allpaths}
        if missing and all(r["prerequisite"] in targets|set(missing) for r in rows):
            check(not current,"An unlanded external prerequisite unexpectedly passes")
        draft_name = {2:"second",3:"third",4:"fourth"}[wave] + "-batch-pr-draft.json"
        draft_path = CANDIDATES + "/" + draft_name
        draft_revision = git(args.repo,"rev-parse",(args.draft_revision or args.worker_revision)+"^{commit}").decode().strip()
        draft = json.loads(show(args.repo,draft_revision,draft_path))
        listed = draft.get("sources") or draft["source_files"]
        check({r["path"]:r["sha256"] for r in listed}=={r["path"]:r["sha256"] for r in req},
              "The draft does not describe the exact source set")
        check(draft["body"].startswith("Agent: Codex\nModel: GPT-6 Astra Pro\n") and
              all(binding["run_url"] in draft["body"] for binding in bindings.values()),
              "Draft credits or accepted stock links are incomplete")
        required = draft["required_existing_upstream"]
        if set(required)=={"path","sha256"}:
            required={required["path"]:required["sha256"]}
        check(set(expected)==set(required) and
              all(required[path]==registration[path]["sha256"] for path in expected),
              "The draft requires a different upstream parent")
        check(draft["wave"]==wave and draft["base_repository"]=="lefttosolve2/open-math-agents" and
              len(registration)==14 and len(accepted_family)==14, "The complete 14-file release must have accepted receipts")
        return {"publication_queue_base":args.publisher_revision,
                "publisher_code_blob":git(args.repo,"rev-parse",args.publisher_revision+":tools/oma_publish.py").decode().strip(),
                "source_snapshot":args.worker_revision,"source_worker":SOURCE_BRANCH,"wave":wave,
                "add_to_files":req,"add_to_paired_submissions":pairs,"archive_sources":sources,
                "pr_title":draft["title"],"pr_body":draft["body"],
                "pr_draft_snapshot":draft_revision,"pr_draft_path":draft_path,
                "full_family_stock_accepted":len(accepted_family),"full_family_verification_commit":draft["full_family_verification_commit"],"receipt_bindings":bindings,"external_prerequisite_blobs":expected,
                "observed_upstream":args.upstream_revision,"observed_absent_prerequisites":missing,
                "observed_existing_targets":sorted(targets&set(allpaths)),"enqueued":False,"published":False,
                "offline_publisher_verification":{"checked_tree":tree,"actual_archive_candidate_passed":True,
                       "currently_selected":current,"selected_with_required_parents":projected,"wrote_remote_refs":False}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=["extract","rehearse"]);p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--worker-revision",required=True);p.add_argument("--publisher-revision",required=True)
    p.add_argument("--draft-revision",help="Immutable corrected draft commit; defaults to the worker revision")
    p.add_argument("--upstream-repo",type=Path);p.add_argument("--upstream-revision")
    p.add_argument("--out",type=Path,required=True);p.add_argument("--waves",type=int,nargs="+",choices=(2,3,4),default=[2,3,4])
    a=p.parse_args()
    if a.action=="rehearse" and not (a.upstream_repo and a.upstream_revision):
        p.error("rehearsal needs the upstream repository and immutable revision")
    layout=immutable_inputs(a);evidence=registered(a,layout);outcome={}
    for n in a.waves:
        rows,missing=rows_for_wave(a,layout,evidence,n)
        if rows is None:
            outcome[n]={"missing_stock_acceptance":missing};continue
        if a.action=="extract":
            for r in rows:
                saved(a.out/r["receipt_path"],r["verdict"])
        else:
            packet=rehearse(a,layout,n,rows,evidence)
            saved(a.out/RUN/"clean-submission"/f"wave-{n}-future-cli-intake.json",json_bytes(packet))
        outcome[n]={"verified_files":[r["path"] for r in rows]}
    print(json.dumps(outcome,indent=2))
    return int(any("missing_stock_acceptance" in item for item in outcome.values()))


if __name__=="__main__":
    raise SystemExit(main())
