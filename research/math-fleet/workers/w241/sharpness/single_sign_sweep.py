"""Look for a two-leaf cut on one orientation, using independent conflict-limited searches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "cert"))
from geometric_cnf import FIXED, instance

vs, rows = instance()
ids = {k[1:]: i for i, k in enumerate(vs, 1) if k[0] == "color"}
fixed = {r[:3] for r in FIXED}
body = (f"p cnf {len(vs)} {len(rows)+1}\n" + "".join(" ".join(map(str,c))+" 0\n" for _,c in rows)).encode()


def measure(solver, limit, triple):
    record = {"triple":triple, "limit":limit, "conflicts":{}}
    for sign in [False, True]:
        unit = ids[triple] if sign else -ids[triple]
        r = subprocess.run([solver, "--plain", "--stabilizeonly", "--no-chrono", "-c", str(limit)],
                           input=body+f"{unit} 0\n".encode(), capture_output=True, timeout=75)
        if r.returncode not in {0,20}:
            raise ValueError((triple, sign, r.returncode))
        match = re.search(rb"^c conflicts:\s+(\d+)", r.stdout, re.M)
        if match is None:
            raise ValueError("missing conflict count")
        record["conflicts"][str(sign).lower()] = int(match[1]) if r.returncode==20 else None
        if r.returncode != 20:
            break
    return record


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver")
    parser.add_argument("output",type=Path)
    parser.add_argument("--limit",type=int,default=3900)
    parser.add_argument("--workers",type=int,default=2)
    parser.add_argument("--maximum",type=int,default=1000)
    args=parser.parse_args()
    candidates=sorted((t for t in combinations(range(16),3) if t not in fixed and t[2]>t[0]+2),
                      key=lambda t:(t[2]-t[0],min(t[0],15-t[2]),t))[:args.maximum]
    completed={}
    if args.output.exists():
        for ln in args.output.read_text().splitlines():
            r=json.loads(ln)
            if r["limit"] != args.limit:
                raise ValueError("different search limit")
            completed[tuple(r["triple"])]=r
    remaining=[t for t in candidates if t not in completed]
    with args.output.open("a") as out, ThreadPoolExecutor(max_workers=args.workers) as e:
        for r in e.map(lambda t:measure(args.solver,args.limit,t),remaining):
            print(json.dumps(r),file=out,flush=True)
            if r["conflicts"].get("true") is not None:
                print("two complete halves",r,flush=True)
