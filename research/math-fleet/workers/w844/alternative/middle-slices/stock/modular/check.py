"""Check the shared arithmetic once and retain a verdict for each group of original equations."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("formal", type=Path)
parser.add_argument("results", type=Path)
args = parser.parse_args()
formal = args.formal.resolve()
logs = args.results.resolve()
logs.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
spec = json.loads((here / "modules.json").read_text(encoding="utf-8"))
objects = formal / ".lake/build/lib/lean"
objects.mkdir(parents=True, exist_ok=True)
subprocess.run(["node", str(here / "materialize.cjs"), str(formal)], check=True)
results = []
for module in spec["modules"]:
    name = module["name"]
    receipt = logs / (name + ".log")
    source = formal / (name + ".lean")
    target = objects / (name + ".olean")
    assert hashlib.sha256(source.read_bytes()).hexdigest() == module["sha256"]
    command = ["lake", "env", "lean", "-j", "2", "-DautoImplicit=true",
               "-DrelaxedAutoImplicit=true", "-o", str(target), source.name]
    with receipt.open("wb") as stream:
        process = subprocess.run(command, cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
    text = receipt.read_text(encoding="utf-8", errors="replace")
    row = {"module": name, "source_sha256": module["sha256"], "command": command,
           "exit": process.returncode, "olean_sha256": hashlib.sha256(target.read_bytes()).hexdigest()
           if process.returncode == 0 and target.is_file() else None}
    results.append(row)
    (logs / "modules.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(name, row["exit"], text[-1200:], flush=True)
    process.check_returncode()
    if name in ("W844JoinedWindow1", "W844JoinedWindow2", "W844JoinedBoth"):
        declaration = {"W844JoinedWindow1":"window1", "W844JoinedWindow2":"window2", "W844JoinedBoth":"both"}[name]
        msg = "'W844JoinedValues." + declaration + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        assert msg in " ".join(text.split())
