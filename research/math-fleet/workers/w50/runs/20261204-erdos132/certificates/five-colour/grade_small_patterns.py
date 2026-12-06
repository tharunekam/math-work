"""Grade the 33 exactly-five-colour five-site polynomial obstructions in stock Lean."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

from four_colour_kernel import check_batch

def main():
    packet = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    out.mkdir(parents=True)
    raw = (packet/"certificates/five-colour/five-site-exact-five.jsonl").read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != "7a7d705f8237372ceb01807dc6297f1018cf1b7ee727d2314719853f0333012f":
        raise ValueError("wrong subset of the released certificate data")
    rows = [json.loads(line) for line in raw.splitlines()]
    keys = {tuple(row["pattern"]) for row in rows}
    if len(keys) != 33 or len(rows) != 33 or any(row["n"] != 5 or set(row["pattern"]) != set(range(5)) for row in rows):
        raise ValueError("expected 33 distinct five-site five-colour certificates")
    audit = packet/"checks/audit_lean_log.py"
    modules = {}
    for start in range(0,len(rows),6):
        name = "FiveColourFiveSiteBatch" + str(start//6)
        check_batch(rows[start:start+6],name,audit)
        modules[name] = {}
        for suffix in ("lean","olean","log"):
            src = Path(name+"."+suffix)
            modules[name][suffix] = sha256(src.read_bytes()).hexdigest()
            shutil.copyfile(src,out/src.name)
    report = {"released_source":"f60293a1805d5574a842e128c09d9d1d884dc78c",
              "released_level5_sha256":"d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a",
              "subset_sha256":digest,"theorem_count":len(keys),"modules":modules,
              "lean":subprocess.check_output(["lean","--version"],text=True).strip(),"exit":0}
    (out/"kernel.json").write_text(json.dumps(report,indent=2)+"\n")
    print("All 33 exactly-five-colour five-site geometric exclusions accepted.",flush=True)

if __name__=="__main__":
    main()
