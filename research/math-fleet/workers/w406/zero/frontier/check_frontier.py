"""Check the native projection of the original frontier declarations with Lean 4.33.1."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root, results, lean = map(Path, sys.argv[1:4])
root = root.resolve()
results.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(root))
directory = root / "MathFleet/W406/Forest47"
sources = [root / "MathFleet/W114/ZeroThree.lean", directory / "Cuts.lean",
           *sorted(directory.glob("Terminals[0-9][0-9][0-9].lean")), directory / "TerminalFrontier.lean"]
if len(sources) != 158:
    raise ValueError("wrong number of frontier modules")
for i, source in enumerate(sources):
    argv = [str(lean), "-j1", "-DwarningAsError=true", "--root=" + str(root),
            "-o", str(source.with_suffix(".olean")), str(source)]
    proc = subprocess.run(argv, capture_output=True, encoding="utf-8", env=env)
    entry = {"source": str(source.relative_to(root)), "argv": argv, "exit": proc.returncode,
             "stdout": proc.stdout, "stderr": proc.stderr}
    with (results / "commands.jsonl").open("a") as out:
        out.write(json.dumps(entry) + "\n")
    if proc.returncode or proc.stderr:
        raise RuntimeError(f"{source}: {proc.stdout}{proc.stderr}")
    if i >= 2:
        if "does not depend on any axioms" not in proc.stdout and not re.fullmatch(
                r"'[^']+' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]\s*", proc.stdout):
            raise RuntimeError("unexpected axiom report: " + proc.stdout)
    if i % 16 == 0 or i == len(sources) - 1:
        print(f"Completed {i + 1}/{len(sources)}: {source.name}", flush=True)
