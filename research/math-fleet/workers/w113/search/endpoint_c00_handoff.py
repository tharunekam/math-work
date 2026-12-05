"""Wait on a single pinned producer run and publish at most one certified C00 handoff."""
import argparse
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import time
from types import SimpleNamespace
import urllib.request

import endpoint_frontier as ep
import endpoint_c00_capture as cap
import endpoint_c00_successor as su
import endpoint_cones as cones

REQUEST = "endpoint-c00-handoff-47492099404.json"
OLD_RUN = su.SOURCE_RUN
ORIGINAL_RUN = 47494297501
TERMINALS = (3, 4, 2787, 2833, 2834)
SKELETON = {0:(1,2),1:(3,4),2:(2787,2788),2788:(2833,2834)}
OUTDIR = ep.RESULTS.parent


def checked_request():
    expected = {"schema":1,"cell":0,"source_run":OLD_RUN,"source_commit":cap.LAUNCH,
                "alternative_run":ORIGINAL_RUN,"successor_count":24}
    ep.require(json.loads((ep.HERE/REQUEST).read_bytes())==expected, "wrong one-time handoff event")
    ep.require(os.getenv("GITHUB_REPOSITORY")=="tharunekam/math-work" and
               os.getenv("GITHUB_REF")==ep.WORKER_REF and os.getenv("GITHUB_EVENT_NAME")=="push",
               "unexpected handoff repository or event")


def original_sources(head):
    return {n:ep.git_oid(head,cones.OUT/"C00"/f"node{n}.json.xz") for n in TERMINALS}


def original_complete(head, refs, output):
    """Recheck the complete five-terminal W22 cover using its exact inherited contexts."""
    if not all(refs.values()):
        return False
    blobs = {}
    for n in TERMINALS:
        raw = ep.git("cat-file","blob",refs[n]).stdout
        state = json.loads(lzma.decompress(raw))
        if state["pending"]:
            return False
        blobs[n] = raw
    with tarfile.open(cones.CORPUS) as corpus:
        raw = corpus.extractfile("vega13-pareto-20261204T102409Z/cells/00/source.json").read()
    ep.require(ep.digest(raw)==cones.SOURCES[0], "wrong C00 source skeleton")
    original = json.loads(raw)
    tree = {n["id"]:n for n in original["nodes"]}
    ep.require(original["root"]==0 and
               all(tree[n]["kind"]=="split" and (tree[n]["nonnegative"],tree[n]["negative"])==children
                   for n,children in SKELETON.items()), "C00 roots do not cover W22")
    reports = []
    for n in TERMINALS:
        rows,route = cones.cone(cones.CORPUS,0,n)
        ep.require(rows[:13]==[[int(i==j) for j in range(13)] for i in range(13)] and rows[-1]==[1]*13,
                   "cannot derive auxiliary nonnegative sum")
        report = cones.inspect(json.loads(lzma.decompress(blobs[n])),0,n,rows,route)
        ep.require(report["complete_original_cone"], "unresolved original cone")
        reports.append(dict(report,blob=refs[n],sha256=ep.digest(blobs[n])))
    out = {"reason":"complete original C00", "branch_head":head, "source_sha256":cones.SOURCES[0],
           "originals":reports,"whole_original_cell":True,"skeleton":SKELETON}
    ep.atomic(output/"original-c00-five-cones.json",ep.encode(out))
    return True


def response_retry(call):
    for delay in (0,10,20,40,60):
        if delay:
            time.sleep(delay)
        try:
            return call()
        except (OSError,subprocess.SubprocessError) as exc:
            failure=exc
    raise failure


def download(artifact,directory):
    target=directory/f"{artifact['id']}.zip"
    def save():
        request=urllib.request.Request(cap.API+f"/actions/artifacts/{artifact['id']}/zip",
                                       headers={"User-Agent":"W113-one-time-C00","Accept":"application/vnd.github+json"})
        # The signed Actions storage redirect receives no repository token.
        request.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
        with urllib.request.urlopen(request,timeout=180) as src,target.open("wb") as dst:
            shutil.copyfileobj(src,dst,1<<18)
        if target.stat().st_size != artifact["size_in_bytes"]:
            raise OSError("incomplete predecessor artifact download")
    response_retry(save)


def wait_until_quiescent(output):
    probed=None
    while True:
        jobs=response_retry(lambda:cap.get(f"/actions/runs/{OLD_RUN}/jobs?per_page=100"))
        source=[j for j in jobs["jobs"] if j["id"] in su.PREDECESSORS.values()]
        ep.require(len(source)==4,"missing original producer jobs")
        if all(j["status"]=="completed" for j in source):
            run=response_retry(lambda:cap.get(f"/actions/runs/{OLD_RUN}"))
            cap.terminal_jobs(run,jobs)
            return run,jobs
        alternate=response_retry(lambda:cap.get(f"/actions/runs/{ORIGINAL_RUN}/jobs?per_page=100"))
        selected={j["name"]:j for j in alternate["jobs"]}
        if all(selected[f"Cell 0 original node {n}"]["status"]=="completed" for n in TERMINALS):
            head=ep.remote_head()
            ids=original_sources(head)
            if ids!=probed and original_complete(head,ids,output):
                return None,None
            probed=ids
        print("Waiting for terminal producer jobs.",[(j["name"],j["status"]) for j in source],flush=True)
        time.sleep(90)


def publish_candidate(candidate,output):
    """Bind the exact terminal manifest and alternate source objects with a single nonforce ref update."""
    manifest=candidate/su.TRANSFER
    record=json.loads(manifest.read_bytes())
    run_id=int(os.environ["GITHUB_RUN_ID"])
    record["handoff_run_id"]=run_id
    ep.atomic(manifest,json.dumps(record,indent=2).encode()+b"\n")
    relpaths=[Path(su.TRANSFER)]+[f.relative_to(candidate) for f in sorted((candidate/"endpoint-c00-seeds").glob("*.xz"))]
    new_blobs={OUTDIR/f:ep.git("hash-object","-w","--stdin",data=(candidate/f).read_bytes()).stdout.decode().strip()
               for f in relpaths}
    for attempt in range(16):
        head=ep.remote_head()
        existing=ep.load_at(head,OUTDIR/su.TRANSFER)
        if existing:
            return head if json.loads(existing).get("handoff_run_id")==run_id else None
        if original_complete(head,original_sources(head),output):
            return None
        with tempfile.TemporaryDirectory() as directory:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(directory)/"index"))
            ep.git("read-tree",head,env=env)
            for path,oid in new_blobs.items():
                ep.git("update-index","--add","--cacheinfo",f"100644,{oid},{path}",env=env)
            tree=ep.git("write-tree",env=env).stdout.decode().strip()
            commit=ep.git("commit-tree",tree,"-p",head,data=b"W113 seal the four terminal C00 frontier artifacts\n").stdout.decode().strip()
            result=ep.git("push","--quiet","origin",f"{commit}:{ep.WORKER_REF}",check=False)
            if result.returncode==0:
                return commit
        time.sleep(min(16,1+attempt))
    raise RuntimeError("worker ref moved repeatedly; transfer not activated")


def write_outputs(revision):
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        print("active="+("true" if revision else "false"),file=f)
        print("revision="+(revision or ""),file=f)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    checked_request()
    output=args.output;output.mkdir(parents=True,exist_ok=True)
    prior=ep.load_at(ep.remote_head(),OUTDIR/su.TRANSFER)
    if prior and json.loads(prior).get("handoff_run_id")!=int(os.environ["GITHUB_RUN_ID"]):
        write_outputs(None)
        return
    with tempfile.TemporaryDirectory() as temp:
        directory=Path(temp)
        ep.load_inputs(directory)
        run,jobs=wait_until_quiescent(output)
        if run is None:
            write_outputs(None)
            return
        head=ep.remote_head()
        if original_complete(head,original_sources(head),output):
            write_outputs(None)
            return
        evidence=directory/"evidence";evidence.mkdir()
        def final_artifacts():
            result=cap.get(f"/actions/runs/{OLD_RUN}/artifacts?per_page=100")
            available={a["name"] for a in result["artifacts"] if not a["expired"]}
            if not all(f"endpoint-cell0-shard{k}-{run['run_attempt']}" in available for k in ep.SHARDS):
                raise OSError("terminal artifact inventory is still being updated")
            return result
        artifacts=response_retry(final_artifacts)
        for name,data in (("run",run),("jobs",jobs),("artifacts",artifacts)):
            ep.atomic(evidence/f"{name}.json",ep.encode(data))
        for k in ep.SHARDS:
            name=f"endpoint-cell0-shard{k}-{run['run_attempt']}"
            matches=[a for a in artifacts["artifacts"] if a["name"]==name and not a["expired"]]
            ep.require(len(matches)==1,"missing or ambiguous terminal producer artifact")
            download(matches[0],evidence)
        candidate=output/"candidate"
        cap.collect(SimpleNamespace(evidence=evidence,output=candidate,repo=Path.cwd(),ref=head))
        if not (candidate/su.TRANSFER).exists():
            write_outputs(None)
            return
        revision=publish_candidate(candidate,output)
        write_outputs(revision)
        print("Successor authorized at",revision,flush=True)


if __name__=="__main__":
    main()
