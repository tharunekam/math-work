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
bridge = evidence / "research/math-fleet/workers/w93/bridge/SemanticToH3.lean"
base = evidence / "research/math-fleet/workers/w93/bridge/W40SemanticBase.lean"
target = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1"
results.mkdir(exist_ok=True)
search = {p.stem.replace(".", "_").replace("-", "_"): p for p in (canonical / "reductions").glob("*.lean")}
done = set()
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

def module(name):
    if name in done:
        return
    done.add(name)
    prefix = "OMAReductions.R_"
    if not name.startswith(prefix):
        if name.startswith("FormalConjectures."):
            command(["lake", "build", name.replace("«", "").replace("»", "")], "build-" + name + ".log")
        return
    source = search[name[len(prefix):]]
    contents = source.read_bytes()
    inputs.append((hashlib.sha256(contents).hexdigest(), source.name))
    for dep in re.findall(r"^import[ \t]+(\S+)", contents.decode(), re.M):
        module(dep)
    rel = Path(*name.split("."))
    dest = (formal / rel).with_suffix(".lean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(contents)
    obj = (formal / ".lake/build/lib/lean" / rel).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    command(["lake", "env", "lean", "-o", str(obj), str(dest)], "compile-" + name + ".log")

parent = "OMAReductions.R_" + target.replace(".", "_")
module(parent)
bridge_text = bridge.read_text()
base_text = base.read_text()
assert base_text.startswith("import Mathlib")
for path in [bridge, base]:
    inputs.append((hashlib.sha256(path.read_bytes()).hexdigest(), path.name))
out = formal / "W93BridgeAudit.lean"
out.write_text("import " + parent + "\n" + base_text + "\n" + bridge_text + "\n#print axioms W93Bridge.semanticToH3\n")
shutil.copy2(out, results)
(results / "sources.sha256").write_text("".join(h+"  "+p+"\n" for h,p in inputs))
command(["lake", "env", "lean", str(out)], "bridge.log")
log = (results / "bridge.log").read_text()
m = re.search(r"'W93Bridge\.semanticToH3' depends on axioms: \[([^\]]*)\]", log, re.S)
if not m or not {a.strip() for a in m.group(1).split(",")} <= {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("failed exact adapter axiom audit: " + log[-2000:])
print(m.group(0))
