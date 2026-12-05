import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import traceback


def annotate(message):
    safe = str(message).replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print("::error::" + safe, flush=True)


def uncaught(what, cause, trace):
    annotate("".join(traceback.format_exception(what, cause, trace))[-3000:])
    sys.__excepthook__(what, cause, trace)


sys.excepthook = uncaught

formal, canonical, evidence, results = map(lambda p: Path(p).resolve(), sys.argv[1:5])
bridge = evidence / "research/math-fleet/workers/w138/bridge/SemanticToH1.lean"
base = evidence / "research/math-fleet/workers/w138/bridge/W40SemanticBase.lean"
target = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2"
results.mkdir(exist_ok=True)
search = {p.stem.replace(".", "_").replace("-", "_"): p for p in (canonical / "reductions").glob("*.lean")}
inputs = []

def command(args, log):
    with (results / log).open("wb") as out:
        completed = subprocess.run(args, cwd=formal, stdout=out, stderr=subprocess.STDOUT)
    print(log, completed.returncode, flush=True)
    if completed.returncode:
        msg = (results / log).read_text(errors="replace")[-15000:]
        print(msg, flush=True)
        annotate(log + ": " + msg[-3500:])
        raise SystemExit(completed.returncode)

library = formal / "OMAReductions"
library.mkdir(exist_ok=True)
for sanitized, source in search.items():
    raw = source.read_bytes()
    (library / ("R_" + sanitized + ".lean")).write_bytes(raw)
    inputs.append((hashlib.sha256(raw).hexdigest(), source.name))

# Same library registration and build mode as the pinned upstream tools/check.sh.
settings = formal / "lakefile.toml"
with settings.open("a") as config:
    config.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n')
    config.write('leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
parent = "OMAReductions.R_" + target.replace(".", "_")
command(["lake", "build", parent], "build-canonical-ancestry.log")
bridge_text = bridge.read_text()
base_text = base.read_text()
assert base_text.splitlines()[0] == "import Std.Sat.CNF.Basic"
for path in [bridge, base]:
    inputs.append((hashlib.sha256(path.read_bytes()).hexdigest(), path.name))
out = formal / "W138BridgeAudit.lean"
out.write_text("import " + parent + "\nimport Mathlib\n" + base_text + "\n" + bridge_text + "\n#print axioms W138Bridge.semanticToH1\n")
shutil.copy2(out, results)
(results / "sources.sha256").write_text("".join(h+"  "+p+"\n" for h,p in inputs))
command(["lake", "env", "lean", "-j1", str(out)], "bridge.log")
log = (results / "bridge.log").read_text()
m = re.search(r"'W138Bridge\.semanticToH1' depends on axioms: \[([^\]]*)\]", log, re.S)
if not m or not {a.strip() for a in m.group(1).split(",")} <= {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("failed exact adapter axiom audit: " + log[-2000:])
print(m.group(0))

import json
record = {
    "scope": "Kernel verification of the conditional seven-sign solver-to-R2.H1 theorem",
    "source_commit": os.environ["GITHUB_SHA"],
    "upstream_commit": os.environ["CANONICAL"],
    "upstream_parent_blob": "3462c696acc98632d11eea31cf014a0d1b1068fb",
    "formal_conjectures": os.environ["FORMAL"],
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_version": (results / "lean-version.txt").read_text().strip(),
    "compiled_source_sha256": hashlib.sha256(out.read_bytes()).hexdigest(),
    "bridge_sha256": hashlib.sha256(bridge.read_bytes()).hexdigest(),
    "command": ["lake", "env", "lean", "-j1", str(out)],
    "exit_code": 0,
    "output": log,
}
(results / "receipt.json").write_text(json.dumps(record, indent=2) + "\n")
