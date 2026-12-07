"""Replay the Ramsey graph any-field matrix-rigidity theorem with the stock Lean 4.33.1 binary."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

packet = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=packet, text=True).strip())
manifest = json.loads((packet / "native/manifest.json").read_bytes())
lean = shutil.which("lean")
version = subprocess.check_output([lean, "--version"], text=True)
if manifest["lean_commit"] not in version:
    raise SystemExit("Expected the pinned Lean 4.33.1 release")
allowed = {"propext", "Classical.choice", "Quot.sound"}

with tempfile.TemporaryDirectory() as temp:
    stage = Path(temp)
    env = {**os.environ, "LEAN_PATH": str(stage)}
    for info in manifest["files"]:
        name = info["module"]
        source = (repo / info["source"]).read_bytes()
        if hashlib.sha256(source).hexdigest() != info["source_sha256"]:
            raise SystemExit(f"Source pin failed for {name}")
        (stage / f"{name}.lean").write_bytes(source)
        cmd = [lean,"-j1","-DElab.async=false","-DwarningAsError=true","--json",f"--root={stage}",
               "-o",str(stage/f"{name}.olean"),str(stage/f"{name}.lean")]
        result = subprocess.run(cmd,env=env,capture_output=True)
        output = result.stdout+result.stderr
        if result.returncode:
            raise SystemExit(output.decode(errors="replace"))
        diagnostics = [json.loads(line) for line in output.splitlines()]
        expected = re.findall(rb"^#print axioms ([\w.]+)", source, re.M)
        if len(expected) != info["axiom_audits"] or len(expected) != len(diagnostics):
            raise SystemExit(f"Unexpected number of diagnostics for {name}")
        for theorem, report in zip(expected, diagnostics):
            words = report["data"]
            if report["severity"] != "information" or not words.startswith("'"+theorem.decode()+"' "):
                raise SystemExit(words)
            if "does not depend on any axioms" in words:
                continue
            match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", words)
            if not match or not set(match[1].split(", ")).issubset(allowed):
                raise SystemExit(words)
        print(f"{name} accepted ({len(expected)} axiom audits)",flush=True)
print(f"{manifest['modules']} modules and {manifest['axiom_audits']} named axiom audits accepted")
