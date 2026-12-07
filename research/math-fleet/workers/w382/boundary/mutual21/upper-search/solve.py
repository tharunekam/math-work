"""Search for a smaller set of physical crossing progressions covering all 4,433 rows."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import sys
import time

import ortools
from ortools.sat.python import cp_model

here = Path(__file__).resolve().parent
dest = Path(sys.argv[1]).resolve()
dest.mkdir(parents=True, exist_ok=True)
table = here.parent.parent / "crossing-residuals21.tsv"
digest = sha256(table.read_bytes()).hexdigest()
assert digest == "881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a"
pairs = [tuple(map(int, line.split()[:2])) for line in table.read_text().splitlines()]
cols = [(a,d) for a in range(45) for d in range(1,30) if a+d < 45 <= a+2*d and a+3*d < 90]
assert len(pairs) == 4433 and len(cols) == 337
codes = [32*a+d for a,d in cols]
index = {code:i for i,code in enumerate(codes)}
masks = [((1<<a)|(1<<(a+d)), (1<<(89-a-2*d))|(1<<(89-a-3*d))) for a,d in cols]
rows = [tuple(i for i,(l,r) in enumerate(masks) if l & left == l and r & right == r) for left,right in pairs]
assert sum(map(len,rows)) == 60835
minimal, bits = [], []
for row in sorted(set(rows),key=lambda r:(len(r),r)):
    mask = sum(1<<i for i in row)
    if not any(b & mask == b for b in bits):
        minimal.append(row)
        bits.append(mask)
assert len(minimal) == 3122

def witnesses(selected):
    checked = []
    for left,right in pairs:
        sites = {i for i in range(45) if left>>i & 1} | {89-i for i in range(45) if right>>i & 1}
        code = next((c for c in selected if all(c//32 + k*(c%32) in sites for k in range(4))),None)
        if code is None:
            return None
        checked.append(code)
    return checked

seeds = json.loads((here/"starts.json").read_bytes())
best = sorted(seeds["incumbent"])
trials = []
assert len(best)==len(set(best))==35 and witnesses(best) is not None

def store():
    report = {"input_sha256":digest,"solver_version":ortools.__version__,"python":platform.python_version(),
              "source":os.getenv("GITHUB_SHA"),"run":os.getenv("GITHUB_RUN_ID"),"upper":len(best),
              "codes":best,"rows":len(pairs),"minimal_constraints":len(minimal),"trials":trials}
    (dest/"incumbent.json").write_text(json.dumps(report,indent=2)+"\n")
    hit = witnesses(best)
    assert hit is not None
    (dest/"physical-witnesses.tsv").write_text("".join(f"{l}\t{r}\t{c}\n" for (l,r),c in zip(pairs,hit)))

def solve(label,hint,radius,seconds,seed):
    global best
    cap = len(best)-1
    model = cp_model.CpModel()
    x = [model.new_bool_var(f"c{c}") for c in codes]
    for row in minimal:
        model.add_bool_or([x[i] for i in row])
    model.add(sum(x)<=cap)
    if radius is not None:
        model.add(sum(x[index[c]] for c in hint)>=len(hint)-radius)
    for c,variable in zip(codes,x):
        model.add_hint(variable,int(c in hint))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = min(4,os.cpu_count() or 1)
    solver.parameters.random_seed = seed
    solver.parameters.repair_hint = True
    solver.parameters.stop_after_first_solution = True
    start = time.monotonic()
    status = solver.solve(model)
    row = {"mode":label,"removed_from_hint_at_most":radius,"cap":cap,"seed":seed,
           "status":solver.status_name(status),"seconds":time.monotonic()-start}
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        take = [c for c,variable in zip(codes,x) if solver.value(variable)]
        assert len(take)<=cap and witnesses(take) is not None
        best = take
        row["physical_upper"] = len(take)
    trials.append(row)
    store()
    print(json.dumps(row),flush=True)

store()
for i,hint in enumerate(seeds["near"]):
    solve("local",hint,8+i,120,4921+i)
solve("unrestricted",best,None,2400,23107)
