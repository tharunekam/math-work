"""Replay the nine initially unique, still surviving two-host choices."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
p.add_argument("projector", type=Path)
p.add_argument("geometry45", type=Path)
p.add_argument("inputs", type=Path)
p.add_argument("results", type=Path)
a = p.parse_args()
cases = json.loads((a.inputs/"nine.json").read_text())
results = []
for t, k, template, i in sorted(cases, key=lambda row: (row[0] not in (776, 1745), row)):
    output = a.inputs/f"result-{t}.bin"
    call = [a.projector.resolve(), a.geometry45.resolve(), a.inputs/f"classes-{k}.bin",
            a.inputs/f"flags-{k}.bin", a.inputs/f"first-{k}.tsv", a.inputs/f"second-{t}.tsv", output]
    proc = subprocess.run(call, check=True, capture_output=True, text=True)
    record = dict(total=t, primary_model=k, secondary_model=template, row=i, output=proc.stdout.splitlines())
    if output.exists() and record["output"][-1].startswith("consistent "):
        record["flags_sha256"] = hashlib.sha256(output.read_bytes()).hexdigest()
    results.append(record)
    print(record, flush=True)
    a.results.write_text(json.dumps(results, indent=2) + "\n")
