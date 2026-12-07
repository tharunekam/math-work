"""Replay the four files against the pinned formal-conjectures checkout."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

source = Path(__file__).resolve().parent
formal = Path(sys.argv[1]).resolve()
receipt = json.loads((source / "receipt.json").read_text())
def git_revision(*args):
    return subprocess.check_output(["git", *args], cwd=formal, text=True).strip()

if git_revision("rev-parse", "HEAD") != receipt["formal_conjectures_commit"]:
    raise SystemExit("formal-conjectures HEAD differs from the receipt")
for entry in receipt["sources"]:
    if git_revision("hash-object", str(source / entry["file"])) != entry["git_blob"]:
        raise SystemExit(f"Source hash differs for {entry['file']}")
subprocess.run(["lake", "build", "FormalConjectures.Other.Rule30"], cwd=formal, check=True)
lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
with tempfile.TemporaryDirectory() as outputs:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([outputs, lean_path]))
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=formal, text=True).strip()
    observed = []
    for entry in receipt["sources"]:
        file = source / entry["file"]
        args = [lean, *receipt["compiler_flags"], "-R", str(source), "-o",
                str(Path(outputs) / (file.stem + ".olean")), str(file)]
        result = subprocess.run(args, cwd=formal, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="")
        result.check_returncode()
        observed.extend(line for line in result.stdout.splitlines()
                        if re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[.*\])", line))
    if observed != receipt["kernel_audits"]:
        raise SystemExit("Axiom declarations differ from the accepted run")
