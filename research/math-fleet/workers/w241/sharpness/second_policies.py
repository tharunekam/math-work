"""Seek a two-leaf cut by trying independent variable permutations for the harder sign."""
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from itertools import combinations
from pathlib import Path
import json
import random
import re
import subprocess
import sys
from single_sign_sweep import fixed, ids, rows, vs

SOLVER, PRIOR, OUTPUT = sys.argv[1:4]
LIMIT = 3900


@cache
def formula(perm):
    mapping = list(range(1, len(vs) + 1))
    if perm:
        random.Random(perm).shuffle(mapping)
    def rename(x):
        return mapping[abs(x)-1] * (1 if x > 0 else -1)
    base = "p cnf %d %d\n" % (len(mapping), len(rows)+1)
    base += "".join(" ".join(str(rename(x)) for x in clause) + " 0\n" for _, clause in rows)
    return mapping, base.encode()


def measure(job):
    triple, sign, perm = job
    mapping, cnf = formula(perm)
    unit = mapping[ids[triple]-1] * (1 if sign else -1)
    r = subprocess.run([SOLVER, "--plain", "--stabilizeonly", "--no-chrono", "-c", str(LIMIT)],
                       input=cnf + f"{unit} 0\n".encode(), capture_output=True, timeout=90)
    if r.returncode not in (0,20):
        raise ValueError((triple, sign, perm, r.returncode))
    m = re.search(rb"^c conflicts:\s+(\d+)", r.stdout, re.M)
    if not m and not ((r.returncode == 20 and b"s UNSATISFIABLE" in r.stdout) or r.returncode == 0):
        raise ValueError("missing solver result for " + str(job))
    return {"triple":triple, "sign":sign, "permutation":perm,
            "conflicts":(int(m[1]) if m else 0) if r.returncode==20 else None}


seen, best = {}, {}


def absorb(row):
    triple, sign, perm = tuple(row["triple"]), row["sign"], row["permutation"]
    value = row["conflicts"]
    seen[triple,sign,perm] = value
    old = best.get((triple,sign))
    if value is not None and (old is None or value < old["conflicts"]):
        best[triple,sign] = row


if __name__ == "__main__":
    for line in Path(PRIOR).read_text().splitlines():
        r = json.loads(line)
        for key, count in r["conflicts"].items():
            absorb({"triple":r["triple"], "sign":key=="true", "permutation":0, "conflicts":count})
    if Path(OUTPUT).exists():
        for line in Path(OUTPUT).read_text().splitlines():
            absorb(json.loads(line))
    triples = [t for t in combinations(range(16),3) if t not in fixed]
    with open(OUTPUT, "a") as log, ThreadPoolExecutor(max_workers=2) as pool:
        for perm in [0,3,4,7,19,23,26,29,47]:
            formula(perm)
            tasks = [(t,s,perm) for t in triples for s in (False,True)
                     if (t,s,perm) not in seen and (perm==0 or ((t,not s) in best and (t,s) not in best))]
            for row in pool.map(measure, tasks):
                print(json.dumps(row), file=log, flush=True)
                absorb(row)
            pairs=[(t,best[t,False],best[t,True]) for t in triples if (t,False) in best and (t,True) in best]
            print("permutation",perm,"jobs",len(tasks),"two complete halves",pairs[:5],flush=True)
            if pairs:
                break
