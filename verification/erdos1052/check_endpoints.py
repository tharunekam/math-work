"""Replay the public endpoint theorems with the pinned Lean compiler."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

MODULES = {
    "UnaryPathRecovery": ["eq_of_width_offsets", "eq_of_width_advance", "eq_of_advance"],
    "MersennePathClassification": ["mersenne_dimensions", "decodeMersennePath", "decode_mersenne_advance",
                                   "mersenne_path_unique", "exists_mersenne_path", "advance_decoded_mersenne"],
    "UnaryPathRange": ["offsets_range_iff", "endpoint_range_iff", "endpoint_deficit_iff"],
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")

def main():
    source, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=True)
    results = {}
    for module, short_names in MODULES.items():
        original = (source / (module + ".lean")).read_bytes()
        names = ["UnarySupplierPath." + name for name in short_names]
        probe = output / (module + ".lean")
        probe.write_bytes(original + b"\n" + "".join("#print axioms " + name + "\n" for name in names).encode())
        command = ["lean", "-j1", "-DwarningAsError=true", probe.name]
        run = subprocess.run(command, cwd=output, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (output / (module + ".log")).write_text(run.stdout)
        reports = [REPORT.fullmatch(line) for line in run.stdout.splitlines()]
        axioms = {
            match[1]: [a.strip() for a in (match[2] or "").split(",") if a.strip()]
            for match in reports if match
        }
        clean = (run.returncode == 0 and len(reports) == len(names) and all(reports)
                 and set(axioms) == set(names) and all(set(values) <= AXIOMS for values in axioms.values()))
        results[module] = {"sha256": hashlib.sha256(original).hexdigest(), "command": command,
                           "returncode": run.returncode, "clean": clean, "axioms": axioms}
        print(run.stdout, end="", flush=True)
    (output / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    return int(any(not row["clean"] for row in results.values()))

if __name__ == "__main__":
    sys.exit(main())
