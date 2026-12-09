"""Recover the remaining proof leaves first, then kernel-check the complete registered Wilson argument."""
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import time

HERE = Path.cwd()
OUT = HERE / "results" / "numerical"
PROOF = HERE / "inputs" / "research/math-fleet/workers/w9061635/verification/partitioned/proofs/oeis-a059958.R1.H2.R1.H2.lean"
DRIVER = HERE / "portable" / "research/math-fleet/workers/w47/runs/a059958-verification/check_partition_modules.py"
SOURCE = HERE / "worker" / "research/math-fleet/workers/w9061635/verification/registered-consequences"
RECORD = HERE / "statements" / "research/math-fleet/workers/w47/runs/a059958-verification/RecordConsequences.lean"
PRIOR_LAST = 2816
REMAINING = 199621
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")

def compile_module(name, work, cmd, env):
    start = time.monotonic()
    log = work / (name + ".log")
    with log.open("wb") as stream:
        cp = subprocess.run(cmd, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
    raw = log.read_bytes().decode("utf-8", errors="replace")
    result = {"module": name, "source_sha256": digest((work / (name + ".lean")).read_bytes()),
              "command": cmd, "lean": VERSION, "exit": cp.returncode,
              "seconds": round(time.monotonic() - start, 3), "stdout": raw}
    if cp.returncode == 0:
        obj = (work / (name + ".olean")).read_bytes()
        assert len(obj) > 128 and obj.startswith(b"olean" + bytes([2])), name
        result.update(olean_sha256=digest(obj), olean_bytes=len(obj))
    write(work / (name + ".json"), result)
    if cp.returncode:
        print(name, cp.returncode, raw, flush=True)
        raise RuntimeError(name)
    return result

def audit(name, result):
    text = result["stdout"]
    mark = "'" + name + "'"
    if mark + " does not depend on any axioms" in text:
        return []
    line = re.search(re.escape(mark) + r" depends on axioms: \[([^\]]*)\]", text)
    assert line and "sorryAx" not in text, (name, text)
    axioms = [a.strip() for a in line.group(1).split(",") if a.strip()]
    assert set(axioms) <= ALLOWED, (name, axioms)
    return axioms

def check_stored(name):
    row = json.loads((OUT / (name + ".json")).read_bytes())
    assert row["exit"] == 0 and row["module"] == name and row["lean"] == VERSION
    assert row["source_sha256"] == digest((OUT / (name + ".lean")).read_bytes())
    assert row["olean_sha256"] == digest((OUT / (name + ".olean")).read_bytes())
    return row

def read_generator():
    spec = spec_from_file_location("portable", DRIVER)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def chain():
    gen = read_generator()
    OUT.mkdir(parents=True, exist_ok=True)
    leaves, joins = gen.setup(PROOF, OUT)
    assert (len(leaves), len(joins)) == (142, 22)
    return leaves, joins

def leaf_weights():
    raw = PROOF.read_text(encoding="utf-8")
    primes = json.loads(re.search(r"def allowed : List Nat := (\[.*?\])", raw)[1])
    W = 567969628457303709
    bound = W * (W + 1)
    table = [[math.prod(primes[i:i+k]) for k in range(25)] for i in range(len(primes)+1)]
    def count(i,k,a):
        if k == 0:
            return bound // a
        total = 0
        for j in range(i, len(primes)-k+1):
            if a * table[j][k] > bound: break
            total += count(j+1,k-1,a*primes[j])
        return total
    matches = re.findall(r"^theorem c(\d+) : A059958ModularSearch\.holds (\d+) (\d+) (\d+) := by decide \+kernel$", raw, re.M)
    weights = {int(n): count(int(i),int(k),int(a)) for n,i,k,a in matches}
    assert len(weights) == 1704 and sum(weights.values()) == 1310494
    assert sum(w for n,w in weights.items() if n > PRIOR_LAST) == REMAINING
    return weights

def parallel_check(mods, env):
    def check(name):
        print("checking", name, flush=True)
        cmd = ["lean", "-j1", "-DElab.async=false", "-M2000", "-DwarningAsError=true",
               "-o", name + ".olean", name + ".lean"]
        return compile_module(name, OUT, cmd, env)
    with ThreadPoolExecutor(max_workers=3) as pool:
        return list(pool.map(check, mods))

def segment(mode):
    leaves, joins = chain()
    env = dict(os.environ, LEAN_PATH=str(OUT), LEAN_NUM_THREADS="1")
    weights = leaf_weights()
    leaf_numbers = {m: list(map(int, re.findall(r"^theorem c(\d+)", (OUT/(m+".lean")).read_text(), re.M))) for m in leaves}
    ordered = [i for m in leaves for i in leaf_numbers[m]]
    assert ordered == sorted(weights)
    suffix = [m for m in leaves if max(leaf_numbers[m]) > PRIOR_LAST]
    if mode == "suffix":
        parallel_check(["A059958NumericCore"], env)
        receipts = parallel_check(suffix, env)
        write(OUT / "suffix-complete.json", {"previous_last_node":PRIOR_LAST, "previous_cumulative":1110873,
              "missing_candidates":REMAINING, "checked_candidate_count_including_overlap":sum(weights[i] for m in suffix for i in leaf_numbers[m]),
              "overlapping_group_candidates":sum(weights[i] for m in suffix for i in leaf_numbers[m] if i <= PRIOR_LAST),
              "new_leaf_ids":[i for m in suffix for i in leaf_numbers[m] if i>PRIOR_LAST], "receipts":receipts})
        print("SUFFIX ALL VERIFIED", REMAINING, flush=True)
        return
    for m in ["A059958NumericCore"] + suffix:
        check_stored(m)
    parallel_check([m for m in leaves if m not in suffix], env)
    for m in joins + ["A059958NumericComplete"]:
        parallel_check([m], env)
    receipts = [check_stored(m) for m in ["A059958NumericCore"] + leaves + joins + ["A059958NumericComplete"]]
    final = receipts[-1]
    write(OUT / "complete.json", {"submitted_sha256":digest(PROOF.read_bytes()), "lean":VERSION,
          "nodes":3407, "leaves":1704, "joins":1703, "candidate_multiples":sum(weights.values()),
          "previous_suffix_check": "suffix-complete.json", "modules":len(receipts),
          "numeric_axioms":audit("A059958Partitions.complete", final), "receipts":receipts})
    print("ALL 3407 NUMERICAL DECLARATIONS VERIFIED", final["stdout"], flush=True)

def finish():
    formal = HERE / "formal"
    work = HERE / "results" / "terminal"
    work.mkdir(exist_ok=True)
    files = {"RecordConsequences":RECORD, "WilsonRecordFromPartition":SOURCE/"WilsonRecordFromPartition.lean"}
    base = subprocess.check_output(["lake","env","python3","-c",'import os; print(os.environ["LEAN_PATH"])'], cwd=formal, text=True).strip()
    lpath = os.pathsep.join([str(work), str(OUT)] + [str((formal/e).resolve()) for e in base.split(os.pathsep) if e])
    env = dict(os.environ, LEAN_PATH=lpath, LEAN_NUM_THREADS="2")
    receipts = []
    for name, source in files.items():
        data = source.read_bytes()
        assert not re.search(rb"(?<!\w)(?:sorry|admit|axiom|unsafe)(?!\w)", data)
        (work/(name+".lean")).write_bytes(data)
        receipts.append(compile_module(name, work, ["lean", "-j2", "-M6500", "-DwarningAsError=true",
                                                     "-o", name+".olean", name+".lean"], env))
    targets = ["A059958Partitions.complete", "A059958Core.transferRegistered", "OMA.solution",
               "A059958Record.verified_maximum_through_witness", "A059958Record.verified_higher_thresholds",
               "A059958Record.verified_wilson_at_twenty_three"]
    audits = {n:audit(n,receipts[-1]) for n in targets}
    write(work/"canonical-complete.json",{"source_pin":os.environ["ENDPOINT_PIN"],"submitted_git_blob":"2979767c099d6e4470f2df4701656ddee2373181","canonical_target":"OMA.R_oeis_a059958_R1_H2_R1.H2","axioms":audits,"receipts":receipts})
    print("CANONICAL H2 AND THREE UNCONDITIONAL CONSEQUENCES",receipts[-1]["stdout"],flush=True)

if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=["suffix","prefix","terminal"])
    args=ap.parse_args()
    VERSION=subprocess.check_output(["lean","--version"],text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in VERSION,VERSION
    if args.mode == "terminal": finish()
    else: segment(args.mode)
