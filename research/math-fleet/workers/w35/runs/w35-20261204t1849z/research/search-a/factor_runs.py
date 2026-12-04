#!/usr/bin/env python3
"""Bounded, recorded GMP-ECM/P-1 searches on assigned exact cofactors."""
import argparse
import concurrent.futures
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path
from search import ROOT, QS, record, verify_witness

parser = argparse.ArgumentParser()
parser.add_argument("--method", choices=["pm1","ecm"], required=True)
parser.add_argument("--b1", type=int, default=10000)
parser.add_argument("--b2", type=int, default=1000000)
parser.add_argument("--base", type=int, default=3)
parser.add_argument("--seed-start", type=int, default=1000)
parser.add_argument("--curves", type=int, default=1)
parser.add_argument("--workers", type=int, default=2)
parser.add_argument("--timeout", type=int, default=180)
parser.add_argument("--q", type=int, nargs="+", choices=QS, default=QS)
parser.add_argument("--part", choices=["L","M"], nargs="+", default=["L","M"])
args = parser.parse_args()
exe = ROOT.parent / "tools/bin/ecm"
logdir = ROOT / "factor-runs"
logdir.mkdir(exist_ok=True)


def run(q, part, seed):
    input_path = ROOT/f"aur-q{q}-{part}.txt"
    raw_input = input_path.read_bytes()
    n = int(raw_input)
    name = f"{args.method}-q{q}-{part}-b{args.b1}-{args.b2}-x{seed}"
    command = [str(exe), "-maxmem", "128"]
    if args.method == "pm1":
        command += ["-pm1","-x0",str(seed),"-go",str(4*q)]
    else:
        command += ["-sigma",str(seed)]
    command += [str(args.b1),str(args.b2)]
    start = time.monotonic()
    try:
        completed = subprocess.run(command,input=raw_input,capture_output=True,
                                   timeout=args.timeout)
        output, error, code = completed.stdout, completed.stderr, completed.returncode
        timed_out = False
    except subprocess.TimeoutExpired as exc:
        output, error, code = exc.stdout or b"", exc.stderr or b"", None
        timed_out = True
    (logdir/(name+".stdout")).write_bytes(output)
    (logdir/(name+".stderr")).write_bytes(error)
    row = {"event":"factor_run", "q":q,"part":part,"method":args.method,
           "command":command,"input":str(input_path),
           "input_sha256":hashlib.sha256(raw_input).hexdigest(),
           "exit_code":code,"timed_out":timed_out,
           "seconds":time.monotonic()-start,"log_stem":str(logdir/name),"factors":[]}
    for factor_string in re.findall(rb"Factor found[^\n:]*:\s*(\d+)", output):
        d = int(factor_string)
        assert n%d == 0
        if not 1 < d < n:
            continue
        assert pow(2,2*q,d)==d-1
        f = {"r":str(d),"digits":len(str(d)),"mod3":d%3,"mod5":d%5,
             "divides_input":True,"divides_power_plus_one":True}
        if d%3==2 and d%5!=0:
            f["witness_checks"] = verify_witness(q,d)
            (ROOT/f"witness-{q}.json").write_text(json.dumps({"q":q,**f},indent=2)+"\n")
        row["factors"].append(f)
    (logdir/(name+".json")).write_text(json.dumps(row,indent=2)+"\n")
    return row


tasks = [(q,p,s)
         for s in ([args.base] if args.method=="pm1" else range(args.seed_start,args.seed_start+args.curves))
         for q in args.q for p in args.part]
record({"event":"factor_batch_start","method":args.method,"tasks":len(tasks),
        "b1":args.b1,"b2":args.b2,"timeout_seconds":args.timeout,"workers":args.workers})
with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
    futures = [pool.submit(run,*task) for task in tasks]
    for future in concurrent.futures.as_completed(futures):
        record(future.result())
