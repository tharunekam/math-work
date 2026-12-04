#!/usr/bin/env python3
"""Try deleting one non-fixed vertex from the exact finite constraint system."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import time

from generate_cnf import generate

root = Path(__file__).resolve().parent
out = root / "vertex-probes"
out.mkdir(exist_ok=True)
variables, clauses, provenance, _ = generate(16, True, False, True)
fixed_vertices = {5, 6, 7, 8, 9, 10}


def vertices(info):
    if info["family"].startswith("packet"):
        return info["indices"][:4]
    if info["family"] == "fixed":
        return info["indices"][:3]
    return info["indices"]


def run(removed):
    label = "without-" + str(removed)
    kept = [c for c, meta in zip(clauses, provenance) if removed not in vertices(meta)]
    cnf = out / (label + ".cnf")
    cnf.write_text(f"p cnf {len(variables)} {len(kept)}\n" +
                   "".join(" ".join(map(str, c)) + " 0\n" for c in kept))
    command = [str(root / "cadical/build/cadical"), "-t", "15", "-w",
               str(out / (label + ".solution")), str(cnf)]
    start = time.monotonic()
    with (out / (label + ".log")).open("w") as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, timeout=25)
    report = {"removed_vertex": removed, "remaining_vertices": 15,
              "clause_count": len(kept), "exit_code": result.returncode,
              "elapsed_seconds": time.monotonic() - start}
    print(json.dumps(report), flush=True)
    return report


with ThreadPoolExecutor(max_workers=4) as pool:
    results = list(pool.map(run, sorted(set(range(16)) - fixed_vertices)))
(out / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
