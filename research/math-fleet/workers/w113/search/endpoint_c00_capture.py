"""Seal terminal producer artifacts and verify their union before the successor becomes eligible."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request
import zipfile
import lzma

import endpoint_frontier as ep
import endpoint_c00_successor as successor

LAUNCH = "072cf2b680ee401b8a8cef4f00ae5e01a8634c1b"
WORKFLOW = 441767594
API = "https://api.github.com/repos/tharunekam/math-work"
BRANCH = "research/math-fleet/w113"


def get(path):
    headers = {"User-Agent": "W113-quiescent-frontier-replay", "Accept": "application/vnd.github+json"}
    if os.getenv("GH_TOKEN"):
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    with urllib.request.urlopen(urllib.request.Request(API + path, headers=headers), timeout=40) as response:
        return json.load(response)


def terminal_jobs(run, jobs):
    ep.require(run["id"] == successor.SOURCE_RUN and run["head_sha"] == LAUNCH and
               run["workflow_id"] == WORKFLOW and run["head_branch"] == BRANCH, "wrong active predecessor")
    by_id = {j["id"]: j for j in jobs["jobs"]}
    result = []
    for old, jid in successor.PREDECESSORS.items():
        j = by_id.get(jid)
        ep.require(j and j["name"] == f"search (0, {old})" and j["status"] == "completed" and
                   j["conclusion"] == "success" and j["completed_at"], f"C00 producer {old} is not terminal")
        result.append(j)
    return result


def validate_live(manifest, directory):
    """Check live producer status and exact fresh GitHub artifact metadata, using read-only endpoints."""
    run = get(f"/actions/runs/{successor.SOURCE_RUN}")
    jobs = get(f"/actions/runs/{successor.SOURCE_RUN}/jobs?per_page=100")
    terminal = terminal_jobs(run, jobs)
    ep.require(run["run_attempt"] == manifest["source_attempt"], "source run was retried")
    artifacts = get(f"/actions/runs/{successor.SOURCE_RUN}/artifacts?per_page=100")["artifacts"]
    by_id = {a["id"]: a for a in artifacts}
    for old, record in enumerate(manifest["producers"]):
        a = by_id[record["artifact_id"]]
        ep.require(a["digest"] == "sha256:" + record["artifact_sha256"] and
                   a["name"] == f"endpoint-cell0-shard{old}-{run['run_attempt']}" and
                   terminal[old]["completed_at"] == record["completed_at"], "changed producer attestation")
    page = 1
    while True:
        active = get(f"/actions/workflows/{WORKFLOW}/runs?branch=research%2Fmath-fleet%2Fw113&per_page=100&page={page}")
        ep.require(all(r["id"] == successor.SOURCE_RUN or r["status"] == "completed"
                       for r in active["workflow_runs"]), "another global producer run is active on W113")
        if len(active["workflow_runs"]) < 100:
            break
        page += 1
    ep.load_inputs(directory)
    base = ep.read_base(directory, 0)
    transfer_sha, prior = successor.load_transfer(ep.HERE/successor.TRANSFER, base, ep.HERE)
    ep.require(manifest["source_launch_commit"] == LAUNCH and re.fullmatch(r"[0-9a-f]{40}", manifest["checkpoint_commit"]), "wrong producer commit")
    ep.require(any(d["pending"] for d in prior.values()), "no unresolved C00 roots to schedule")
    exact = ep.replay(base, prior, directory)
    ep.require(all(exact[k] == manifest["verified_baseline"][k] for k in
                   ("cell","packet_sha256","closed_leaves","open_leaves","whole_cell","exact_endpoint_policies","coefficient_equalities")),
               "inherited exact replay disagrees with sealed manifest")
    print("Confirmed terminal predecessor jobs and verified 24 disjoint successor ownership lists", transfer_sha)


def collect(args):
    evidence, output = args.evidence, args.output
    run = json.loads((evidence/"run.json").read_bytes())
    jobs = terminal_jobs(run, json.loads((evidence/"jobs.json").read_bytes()))
    artifacts = json.loads((evidence/"artifacts.json").read_bytes())["artifacts"]
    source = {a["name"]: a for a in artifacts}
    head = subprocess.check_output(["git","-C",str(args.repo),"rev-parse",args.ref+"^{commit}"]).decode().strip()
    manifest = {"schema":1,"kind":"quiescent-c00","source_run":successor.SOURCE_RUN,
                "source_attempt":run["run_attempt"],"source_launch_commit":LAUNCH,"checkpoint_commit":head,
                "frozen_sha256":ep.FROZEN_SHA,"parts_per_shard":successor.PARTS,"producers":[]}
    previous = {}
    with tempfile.TemporaryDirectory() as t:
        directory=Path(t)
        ep.load_inputs(directory)
        base=ep.read_base(directory,0)
        for k,j in enumerate(jobs):
            name=f"endpoint-cell0-shard{k}-{run['run_attempt']}"
            a=source[name]
            ep.require(a["workflow_run"]["id"]==successor.SOURCE_RUN and a["workflow_run"]["head_sha"]==LAUNCH,
                       "wrong source artifact run")
            zipped=(evidence/f"{a['id']}.zip").read_bytes()
            ep.require(len(zipped)==a["size_in_bytes"] and "sha256:"+ep.digest(zipped)==a["digest"], "bad artifact bytes")
            with zipfile.ZipFile(evidence/f"{a['id']}.zip") as archive:
                ep.require(archive.testzip() is None,"corrupt source ZIP")
                raw=archive.read(ep.state_file(0,k).name)
                receipt=json.loads(archive.read("replay.json"))
            data=json.loads(lzma.decompress(raw))
            ep.validate_partition(base,data,k)
            rec=receipt["shards"][k]
            ep.require(rec["new_nodes"]==len(data["nodes"]) and rec["remaining_leaves"]==len(data["pending"]),
                       "archived progress disagrees with its exact receipt")
            target=ep.state_file(0,k)
            durable_raw=subprocess.check_output(["git","-C",str(args.repo),"show",f"{head}:{target}"])
            durable=json.loads(lzma.decompress(durable_raw))
            ep.validate_partition(base,durable,k)
            ep.require(all(data["nodes"].get(p)==v for p,v in durable["nodes"].items()),
                       "a durable, previously verified node is absent from the terminal artifact")
            if raw==durable_raw:
                rel=Path("endpoint-results")/target.name
            else:
                rel=Path("endpoint-c00-seeds")/f"producer{k}-{ep.digest(raw)}.json.xz"
                ep.atomic(output/rel,raw)
            previous[k]=data
            manifest["producers"].append({"shard":k,"job_id":j["id"],"job_status":j["status"],
                "job_conclusion":j["conclusion"],"completed_at":j["completed_at"],"artifact_id":a["id"],
                "artifact_sha256":ep.digest(zipped),"source_sha256":ep.digest(raw),"source_blob":successor.blob(raw),
                "durable_blob":successor.blob(durable_raw),"source_path":str(rel),
                "nodes":len(data["nodes"]),"open_leaves":len(data["pending"]),
                "ordered_pending_sha256":ep.digest(ep.encode(data["pending"]))})
        report=ep.replay(base,previous,directory)
        manifest["verified_baseline"]={k:report[k] for k in
            ("cell","packet_sha256","closed_leaves","open_leaves","whole_cell","exact_endpoint_policies","coefficient_equalities")}
        ep.atomic(output/"baseline-replay.json",ep.encode(report))
        if report["whole_cell"]:
            import shutil
            with (directory/'replay-cell00.json').open('rb') as src,lzma.open(output/'cell00.json.xz','wb',preset=3) as dst:
                shutil.copyfileobj(src,dst)
            print("All four C00 producers closed; no activation manifest created.", flush=True)
            return
        ep.atomic(output/successor.TRANSFER,json.dumps(manifest,indent=2).encode()+b"\n")
        print("Terminal C00 capture verified",report["open_leaves"],"pending",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="mode",required=True)
    sub.add_parser("validate-live")
    c=sub.add_parser("collect")
    c.add_argument("--evidence",type=Path,required=True)
    c.add_argument("--repo",type=Path,required=True)
    c.add_argument("--ref",required=True)
    c.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    if a.mode=="collect":collect(a)
    else:
        with tempfile.TemporaryDirectory() as t:
            validate_live(json.loads((ep.HERE/successor.TRANSFER).read_bytes()),Path(t))


if __name__=="__main__":main()
