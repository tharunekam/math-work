"""Recheck the low-order baseline, then extend under a 1 GiB address-space limit."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys

here = Path(__file__).resolve().parent
binary = here / "quotient_layers"
source = here / "quotient_layers.cpp"
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()

small = here.parent / "crosscheck-2-43.jsonl"
large = here.parent / "exploration-44-200.jsonl"
expected = {x["n"]: x for p in (small, large) for x in map(json.loads, p.read_text().splitlines())}
assert set(expected) >= set(range(3, 201))
groups = [("crosscheck", list(range(3, 201))), ("extension", [*range(201,257),343,512,625,729,945,1024])]
addr_max = 1024**3
def limit():
    resource.setrlimit(resource.RLIMIT_AS, (addr_max, addr_max))
    os.nice(6)
meta = {"scope":"Finite research calculation; no Lean verification or universal theorem.",
        "source_sha256":sha(source),"binary_sha256":sha(binary),"runner_sha256":sha(Path(__file__)),
        "baseline_sha256":{p.name:sha(p) for p in (small,large)}, "started_utc":utc(),
        "address_limit_bytes":addr_max, "crosscheck_cases":0,"extension_cases":0,"violation":None}
def checkpoint():
    tmp=here/"receipt.tmp"
    tmp.write_text(json.dumps(meta,indent=2)+"\n")
    os.replace(tmp,here/"receipt.json")

checkpoint()
for phase, moduli in groups:
    meta["phase"]=phase
    target=here/(phase+".jsonl")
    with target.open("x") as out:
        child = subprocess.Popen([str(binary),*map(str,moduli)],text=True,stdout=subprocess.PIPE,preexec_fn=limit)
        try:
            assert child.stdout is not None
            seen=0
            for line in child.stdout:
                row=json.loads(line)
                n=row["n"]
                assert n==moduli[seen] and row["size"]==sum(row["layers"])==2*sum(row["quotient_layers"])
                if phase=="crosscheck" and (row["layers"]!=expected[n]["layers"] or row["size"]!=expected[n]["expected_size"]):
                    raise RuntimeError(f"Full-group baseline disagreement at {n}")
                out.write(line)
                out.flush()
                os.fsync(out.fileno())
                seen+=1
                meta[phase+"_cases"]=seen
                meta["last_n"]=n
                meta["latest_result_utc"]=utc()
                if row["violation"] is not None:
                    meta["violation"]={"n":n,"indices":row["violation"]}
                checkpoint()
                if n%25==0 or n>=256 or row["violation"] is not None:
                    print(phase,n,round(row["elapsed_ms"]/1000,2),"s, violation",row["violation"],flush=True)
            code=child.wait()
            if code not in (0,2) or (code==0 and seen!=len(moduli)) or (code==2 and not meta["violation"]):
                raise RuntimeError(f"{phase} process exited {code} after {seen}/{len(moduli)} moduli")
        except BaseException as e:
            child.terminate()
            child.wait()
            meta["fault"]=str(e)
            checkpoint()
            raise
    meta[phase+"_results_sha256"]=sha(target)
    meta["max_child_rss_kib"]=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if meta["violation"]:
        break
meta["finished_utc"]=utc()
meta["phase"]="violation" if meta["violation"] else "completed"
checkpoint()
print(json.dumps(meta),flush=True)
