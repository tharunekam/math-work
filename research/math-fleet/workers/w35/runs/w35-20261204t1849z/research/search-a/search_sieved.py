#!/usr/bin/env python3
import argparse
import json
import subprocess
from pathlib import Path
from search import QS, ROOT, record, verify_witness

parser = argparse.ArgumentParser()
parser.add_argument("--start", type=int, default=100_000_001)
parser.add_argument("--stop", type=int, default=1_000_000_000)
parser.add_argument("--q", type=int, nargs="+", choices=QS, default=QS)
args = parser.parse_args()
for q in args.q:
    if (ROOT / f"witness-{q}.json").exists():
        continue
    record({"event": "sieved_start", "q": q, "t_start": args.start,
            "t_stop": args.stop, "sieve_prime_bound": 10000})
    child = subprocess.Popen([str(ROOT/"search_sieved"),str(q),str(args.start),str(args.stop)],
                             text=True, stdout=subprocess.PIPE)
    for line in child.stdout:
        row = json.loads(line)
        if row["event"] == "sieved_witness":
            row["checks"] = verify_witness(q,row["r"])
            row["source"] = "arithmetic-progression sieve plus modular exponentiation"
            (ROOT/f"witness-{q}.json").write_text(json.dumps(row,indent=2)+"\n")
        record(row)
    assert child.wait() == 0
