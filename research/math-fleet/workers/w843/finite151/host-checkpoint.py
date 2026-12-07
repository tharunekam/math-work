"""Replay and checkpoint individual cutoff-151 bona fide integer separations on the W843 worker branch."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import time

from datetime import datetime, timezone

sys.path.insert(0, str(Path(__file__).resolve().parent))
from search import search, check_certificate

BRANCH = "research/math-fleet/w843"
FAMILY = Path("research/math-fleet/workers/w843/finite151")


def command(work, *args, check=True):
    result = subprocess.run(["git", "-C", str(work), *args], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if check and result.returncode:
        raise RuntimeError(result.stderr[-1000:])
    return result


def stats(raw, label):
    cert = json.loads(raw)
    result = check_certificate(cert, label)
    def highest(node):
        if "children" in node:
            return max(highest(child) for child in node["children"])
        return max(weight for _, weight in node["sites"])
    result["max_weight"] = highest(cert["tree"])
    return {"sha256":sha256(raw).hexdigest(), **result}


def checkpoint(work, label, raw, result):
    for attempt in range(8):
        command(work, "fetch", "--quiet", "--depth", "1", "origin", "refs/heads/agent-operations")
        control=json.loads(command(work,"show","FETCH_HEAD:research/agent-operations/CONTROL.json").stdout)
        owned=control["tasks"]["lefttosolve:Erdos687.erdos_687.parts.iii"]
        if (owned["run_id"]!="w843-erdos687-jacobsthal" or owned["generation"]!=5 or owned["phase"]!="work"
                or datetime.fromisoformat(owned["expires_at"])<=datetime.now(timezone.utc)):
            raise RuntimeError("current protected custody changed; the new verified source is in the output archive")
        command(work, "fetch", "--quiet", "--depth", "1", "origin", "refs/heads/"+BRANCH)
        base = command(work, "rev-parse", "FETCH_HEAD").stdout.strip()
        command(work, "switch", "--detach", base)
        family = work/FAMILY
        ledger_file = family/"verified.json"
        ledger = json.loads(ledger_file.read_bytes())
        if set(ledger["classes"]) - set(json.loads((family/"plan-eleven.json").read_bytes())["representatives"]):
            raise ValueError("unrecognized old source in the worker ledger")
        if label in ledger["classes"]:
            old = (family/"seed"/(label+".json")).read_bytes()
            if stats(old,label)["sha256"] != ledger["classes"][label]["sha256"]:
                raise ValueError("existing source failed its own exact receipt")
            return
        path = family/"seed"/(label+".json")
        path.write_bytes(raw)
        ledger["classes"][label] = result
        ledger["completed_classes"] = len(ledger["classes"])
        ledger["weighted_leaves"] = sum(c["leaves"] for c in ledger["classes"].values())
        ledger["complete_upper_integer"] = ledger["completed_classes"] == 189
        inventory = "".join(k+" "+v["sha256"]+"\n" for k,v in sorted(ledger["classes"].items()))
        ledger["ordered_class_sha256"] = sha256(inventory.encode()).hexdigest()
        ledger_file.write_bytes((json.dumps(ledger,indent=2)+"\n").encode())
        command(work,"add","--",str(FAMILY/"seed"/(label+".json")),str(FAMILY/"verified.json"))
        command(work,"-c","user.name=codex-math-fleet","-c","user.email=codex-math-fleet@users.noreply.github.com",
                "commit","-m",f"Erdos687 certify cutoff-151 class {label}; {189-len(ledger['classes'])} integer classes remain")
        tip=command(work,"rev-parse","HEAD").stdout.strip()
        pushed=command(work,"push","origin","HEAD:refs/heads/"+BRANCH,check=False)
        if pushed.returncode==0:
            print("PUSHED_VERIFIED_INTEGER",label,tip,ledger["completed_classes"],flush=True)
            return
        command(work,"fetch","--quiet","--depth","1","origin","refs/heads/"+BRANCH)
        actual=command(work,"rev-parse","FETCH_HEAD").stdout.strip()
        if actual==tip:
            return
        if actual==base:
            raise RuntimeError("worker push failed: "+pushed.stderr[-700:])
        time.sleep(0.5*(attempt+1))
    raise RuntimeError("worker advanced during eight consecutive guarded attempts")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("work",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--shard",type=int,required=True)
    ap.add_argument("--shards",type=int,required=True)
    args=ap.parse_args()
    if os.environ.get("GITHUB_REPOSITORY")!="tharunekam/math-work" or os.environ.get("GITHUB_REF")!="refs/heads/"+BRANCH:
        raise RuntimeError("this original applies only to the named W843 worker branch")
    work=args.work.resolve(); output=args.out.resolve(); output.mkdir(parents=True,exist_ok=True)
    ref=command(work,"remote","get-url","origin").stdout.strip().removesuffix(".git")
    if ref!="https://github.com/tharunekam/math-work":
        raise ValueError("wrong worker repository")
    plan=json.loads((work/FAMILY/"plan-eleven.json").read_bytes())
    if plan["fixed_primes"]!=[2,3,5,7,11] or plan["cutoff"]!=151 or plan["width"]!=450 or len(set(plan["representatives"]))!=189:
        raise ValueError("unrecognized finite problem")
    if not 0<=args.shard<args.shards:
        raise ValueError("invalid shard")
    chosen=plan["representatives"][args.shard::args.shards]
    ledger=json.loads((work/FAMILY/"verified.json").read_bytes())
    missing=[k for k in chosen if k not in ledger["classes"]]
    for label in set(chosen)&set(ledger["classes"]):
        raw=(work/FAMILY/"seed"/(label+".json")).read_bytes()
        if stats(raw,label)["sha256"]!=ledger["classes"][label]["sha256"]:
            raise ValueError("bad existing certificate")
    with ProcessPoolExecutor(max_workers=2) as pool:
        jobs={pool.submit(search,label):label for label in missing}
        for task in as_completed(jobs):
            label=jobs[task]
            raw=(json.dumps(task.result(),separators=(",",":"))+"\n").encode()
            proof=stats(raw,label)
            (output/(label+".json")).write_bytes(raw)
            checkpoint(work,label,raw,proof)
    report={"source_classes":chosen,"newly_certified":missing,"cutoff":151,"width":450,
            "complete_shard":True,"lean_kernel_result":None}
    (output/"shard.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())


if __name__=="__main__":
    main()
