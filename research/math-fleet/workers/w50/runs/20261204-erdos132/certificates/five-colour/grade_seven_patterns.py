"""Grade the 30 exactly-five-colour seven-site polynomial obstructions in stock Lean."""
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
    raw = (packet/"certificates/five-colour/seven-site-exact-five.jsonl").read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != "7a7d705f8237372ceb01807dc6297f1018cf1b7ee727d2314719853f0303012f":
        raise ValueError("wrong subset of the released certificate data")
    rows = [json.loads(line) for line in raw.splitlines()]
    keys = {tuple(row["pattern"]) for row in rows}
    if len(keys) != 30 or len(rows) != 30 or any(row["n"] != 7 or set(row["pattern"]) != set(range(5)) for row in rows):
        raise ValueError("expected 30 distinct five-site five-colour certificates")
    audit = packet/"checks/audit_lean_log.py"
    modules = {}
    for start in range(0,len(rows),6):
        name = "FiveColourSevenSiteBatch" + str(start//6)
        check_batch(rows[start:start+6],name,audit)
        modules[name] = {}
        for suffix in ("lean","olean","log"):
            src = Path(name+"."+suffix)
            modules[name][suffix] = sha256(src.read_bytes()).hexdigest()
            shutil.copyfile(src,out/src.name)
    report = {"released_source":"f60293a1805d5574a842e128c09d9d1d884dc78c",
              "released_level7_gzip_sha256":"c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3",
              "subset_sha256":digest,"theorem_count":len(keys),"modules":modules,
              "lean":subprocess.check_output(["lean","--version"],text=True).strip(),"exit":0}
    (out/"kernel.json").write_text(json.dumps(report,indent=2)+"\n")
    print("All 30 exactly-five-colour five-site geometric exclusions accepted.",flush=True)

if __name__=="__main__":
    main()
