"""Measure geometric case splits on the original H2 formula without changing its premises."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cert"))
from geometric_cnf import FIXED, instance

variables, rows = instance()
index = {item[1:]: n for n, item in enumerate(variables, 1) if item[0] == "color"}
clauses = "".join(" ".join(map(str, lits)) + " 0\n" for _, lits in rows)
solver = ROOT.parent / "w125/cadical/build/cadical"
frozen = {tuple(x[:3]) for x in FIXED}

def solve(units):
    extra = "".join(f"{index[triple] * (1 if sign else -1)} 0\n" for triple, sign in units)
    formula = f"p cnf {len(variables)} {len(rows) + len(units)}\n" + clauses + extra
    r = subprocess.run([str(solver), "--plain", "--stabilizeonly", "--no-chrono"],
                       input=formula, text=True, stdout=subprocess.PIPE, check=False)
    if r.returncode != 20:
        raise RuntimeError(f"Unexpected solver status {r.returncode} for {units}")
    match = re.search(r"^c conflicts:\s+(\d+)", r.stdout, re.M)
    if not match:
        raise RuntimeError("Missing conflict statistics")
    return {"units": [[*triple,sign] for triple,sign in units], "conflicts": int(match[1])}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", type=Path, required=True)
    ap.add_argument("--fixed", nargs="*", default=[], help="i,j,k,true or i,j,k,false")
    ap.add_argument("--triples", nargs="*", default=[])
    args = ap.parse_args()
    def split_arg(word):
        fields = word.split(",")
        return tuple(map(int, fields[:3])), len(fields)==4 and fields[3]=="true"
    before = [split_arg(s) for s in args.fixed]
    candidates = [split_arg(s)[0] for s in args.triples] if args.triples else [(i,i+1,i+2) for i in range(14)]
    candidates = [t for t in candidates if t not in frozen and t not in dict(before)]
    jobs = [before+[(t,s)] for t in candidates for s in (False,True)]
    with args.output.open("w") as log, ThreadPoolExecutor(max_workers=3) as pool:
        for out in pool.map(solve,jobs):
            print(json.dumps(out),file=log,flush=True)
if __name__ == "__main__":
    main()
