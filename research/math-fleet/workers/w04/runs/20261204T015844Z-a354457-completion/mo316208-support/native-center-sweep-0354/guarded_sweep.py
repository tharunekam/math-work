"""Run one disjoint full-cap center group under live fleet ownership fences."""
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REQUEST = json.loads((HERE / "SEARCH_QUEUE.json").read_text())
CONTROL_URL = "https://api.github.com/repos/tharunekam/math-work/contents/research/math-fleet/CONTROL.json?ref=math-fleet-control"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def parse_time(text):
    return datetime.fromisoformat(text.replace("Z", "+00:00"))

def check_sources():
    for name, wanted in REQUEST["source_sha256"].items():
        assert digest(ROOT / name) == wanted, f"Source hash mismatch: {name}"
    assert digest(Path(__file__)) == REQUEST["guard_sha256"]

def check_ownership(timeout=20):
    token = os.environ.get("GH_TOKEN")
    headers = {"Accept":"application/vnd.github+json", "User-Agent":"math-fleet-w04-center-sweep"}
    if token:
        headers["Authorization"] = "Bearer " + token
    req = urllib.request.Request(CONTROL_URL, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as response:
        blob = json.load(response)
    control = json.loads(base64.b64decode(blob["content"]))
    now = datetime.now(timezone.utc)
    worker = control["workers"]["w04"]["lease"]
    assert worker and worker["run_id"] == REQUEST["worker_run_id"]
    assert worker["worker_generation"] == 13 and parse_time(worker["expires_at"]) > now
    owner = control["targets"]["mo-316208"]["lease"]
    assert owner and owner["run_id"] == REQUEST["owner_run_id"] and owner["worker"] == "w09"
    assert owner["worker_generation"] == 17 and owner["target_generation"] == 1
    assert parse_time(owner["expires_at"]) > now
    owner_worker = control["workers"]["w09"]["lease"]
    assert owner_worker and owner_worker["run_id"] == REQUEST["owner_run_id"]
    assert owner_worker["worker_generation"] == 17 and owner_worker["target"] == "mo-316208"
    assert parse_time(owner_worker["expires_at"]) > now
    return {"observed_utc":now.isoformat(), "control_blob":blob["sha"],
            "control_revision":control["revision"], "worker_expires":worker["expires_at"],
            "owner_expires":owner["expires_at"], "owner_worker_expires":owner_worker["expires_at"]}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--shard", required=True, type=int)
    parser.add_argument("--check-only", action="store_true")
    args=parser.parse_args()
    centers=REQUEST["center_groups"][str(args.shard)]
    flat=[v for row in REQUEST["center_groups"].values() for v in row]
    assert len(flat)==len(set(flat))==40
    check_sources()
    out=HERE/"results"/f"shard{args.shard}";out.mkdir(parents=True,exist_ok=True)
    checks=[]
    checks.append(check_ownership())
    (out/"initial-ownership.json").write_text(json.dumps(checks[-1],indent=2)+"\n")
    if args.check_only:
        print(json.dumps({"source_binding":"verified","ownership":"live","centers":centers}),flush=True)
        return 0
    command=[sys.executable,"-u",str(ROOT/"search/direct_sweep.py"),"--centers",*map(str,centers),
             "--seconds",str(REQUEST["seconds"]),"--threads","2","--seed",str(970+args.shard),
             "--output",str(out/"solver.json")]
    started=datetime.now(timezone.utc).isoformat();clock=time.monotonic();reason=None
    with (out/"solver.log").open("w") as log:
        process=subprocess.Popen(command,cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        last_check=time.monotonic()
        while process.poll() is None:
            deadline=min(parse_time(checks[-1][key]) for key in
                         ("worker_expires","owner_expires","owner_worker_expires"))
            remaining=(deadline-datetime.now(timezone.utc)).total_seconds()
            if remaining<=2:
                reason="last observed ownership deadline reached";break
            if time.monotonic()-clock>REQUEST["wall_seconds"]:
                reason="supervisor wall limit";break
            if time.monotonic()-last_check>=20 or remaining<25:
                try:
                    checks.append(check_ownership(timeout=min(20,remaining-2)))
                except Exception as error:
                    reason=f"ownership unavailable or changed: {type(error).__name__}";break
                last_check=time.monotonic()
            time.sleep(2)
        if reason:
            try: os.killpg(process.pid,signal.SIGTERM)
            except ProcessLookupError: pass
            try: process.wait(timeout=1)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid,signal.SIGKILL);process.wait()
        code=process.wait()
    check_sources()
    report={"scope":"one disjoint C181 full-cap feasibility group, no root proof",
            "source_sha":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
            "shard":args.shard,"centers":centers,"command":command,
            "started_utc":started,"finished_utc":datetime.now(timezone.utc).isoformat(),
            "elapsed_seconds":time.monotonic()-clock,"process_exit":code,
            "stop_reason":reason,"ownership_checks":checks,
            "input_sha256":REQUEST["source_sha256"],"all_n_proof":False,
            "files":{p.name:digest(p) for p in sorted(out.iterdir()) if p.is_file()}}
    (out/"supervisor.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k not in {"ownership_checks","input_sha256"}}),flush=True)
    candidate=out/"upper-candidate.json"
    if candidate.exists():
        print("UPPER_CAP_CANDIDATE_JSON "+candidate.read_text().strip(),flush=True)
    print((out/"solver.log").read_text(),flush=True)
    return 0 if code==0 and reason is None else 3

if __name__=="__main__":
    raise SystemExit(main())
