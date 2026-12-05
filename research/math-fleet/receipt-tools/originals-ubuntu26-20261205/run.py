"""Run all seven original-archive audits and retain each independent outcome."""
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OUTPUT = Path(sys.argv[1]).resolve()
OUTPUT.mkdir(parents=True, exist_ok=True)
tasks = [
    ("w842", [str(HERE/"stock/audit.py"), str(OUTPUT/"w842"), str(HERE/"stock/w842.json")]),
    ("w841", [str(HERE/"stock/audit.py"), str(OUTPUT/"w841"), str(HERE/"stock/w841.json")]),
    ("failed-originals", [str(HERE/"failed/extract.py"), str(OUTPUT/"failed-originals")]),
    ("w103-rings", [str(HERE/"ring/audit.py"), str(OUTPUT/"w103-rings")]),
    ("w103-ramsey", [str(HERE/"ramsey/audit.py"), str(OUTPUT/"w103-ramsey")]),
]
outcomes = []
for label, arguments in tasks:
    start = datetime.now(timezone.utc).isoformat(timespec="seconds")
    print("BEGIN ORIGINAL AUDITOR " + label, flush=True)
    try:
        result = subprocess.run([sys.executable, "-I", *arguments], timeout=1200)
        status = result.returncode
    except subprocess.TimeoutExpired:
        status = 124
        print("AUDITOR TIMEOUT " + label, flush=True)
    row = {"label": label, "exit": status, "started_at": start,
           "finished_at": datetime.now(timezone.utc).isoformat(timespec="seconds")}
    outcomes.append(row)
    (OUTPUT/"summary.json").write_text(json.dumps(outcomes, indent=2)+"\n")
    print("END ORIGINAL AUDITOR " + json.dumps(row, sort_keys=True), flush=True)
raise SystemExit(int(any(row["exit"] != 0 for row in outcomes)))
