"""Check the classification, preserve both original logs, and audit the four conclusions."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

source, destination = (Path(arg).resolve() for arg in sys.argv[1:])
destination.mkdir(exist_ok=True)
manifest = json.loads((source / "formal.json").read_bytes())
compiler = shutil.which("lean")
version = subprocess.check_output([compiler, "--version"], text=True).strip()
assert version == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
environment = dict(os.environ, LEAN_PATH=str(Path.cwd()) + os.pathsep + os.environ["LEAN_PATH"])
records = []
for module, source_path in (("EvenFourteen", source.parent / "parity/EvenFourteen.lean"),
                            ("Sharp39", source / "Sharp39.lean")):
    data = source_path.read_bytes()
    assert sha256(data).hexdigest() == manifest["sources"][module]
    assert not re.search(rb"\b(sorry|sorryAx|admit|native_decide|implemented_by)\b|^\s*axiom\s", data, re.M)
    Path(module + ".lean").write_bytes(data)
    command = [compiler, "-DwarningAsError=true", "-j1", "-M4096", "-o", module + ".olean", module + ".lean"]
    log = destination / (module + ".log")
    (destination / (module + ".command.json")).write_text(json.dumps(command) + "\n")
    with log.open("wb") as stream:
        result = subprocess.run(command, env=environment, stdout=stream, stderr=subprocess.STDOUT, timeout=7200)
    stdout = log.read_text()
    print(stdout, flush=True)
    assert result.returncode == 0 and not re.search(r"(?m)\b(error|warning):", stdout)
    axioms = {}
    if module == "Sharp39":
        for short in ("sharp_upper", "equality_iff", "actual_maximizers", "globally_maximal"):
            name = "OMA.Erdos142Sharp39." + short
            msg = re.search("'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", stdout)
            assert msg, name
            deps = sorted(x.strip() for x in (msg[1] or "").split(",") if x.strip())
            assert set(deps) <= {"Classical.choice", "propext", "Quot.sound"}
            axioms[name] = deps
    records.append({"module": module, "command": command, "source_sha256": sha256(data).hexdigest(),
                    "object_sha256": sha256(Path(module + ".olean").read_bytes()).hexdigest(),
                    "exit_status": result.returncode, "stdout": stdout, "axioms": axioms})
receipt = {"commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"], "compiler": version, "checks": records}
(destination / "original.json").write_text(json.dumps(receipt, indent=2) + "\n")
