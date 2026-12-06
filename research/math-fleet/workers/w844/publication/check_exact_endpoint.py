"""Assemble the fourteenth-digit prime count from the seven physical accepted proof files."""
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys

workspace = pathlib.Path(os.environ["GITHUB_WORKSPACE"])
canonical = workspace / "canonical"
formal = workspace / "formal"
worker = workspace / "work" / os.environ["WORKER"]
results = workspace / "results" / "exact-endpoints"
results.mkdir(parents=True, exist_ok=True)
index = json.loads((worker / "publication/twenty-endpoint-fork.json").read_bytes())
records = {entry["path"]: entry for entry in index["files"]}
library = formal / ".lake/build/lib/lean"
if not library.is_dir():
    raise RuntimeError("Pinned Formal Conjectures library is missing")
if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=canonical, text=True).strip() != index["head"]:
    raise RuntimeError("Public fork head differs from the verified record")

def compile_module(module, source):
    filename = formal / (module + ".lean")
    filename.write_text(source, encoding="utf8", newline="\n")
    output = library / (module + ".olean")
    command = ["lake", "env", "lean", "-o", str(output), filename.name]
    with (results / (module + ".stdout")).open("wb") as out, (results / (module + ".stderr")).open("wb") as err:
        proc = subprocess.run(command, cwd=formal, stdout=out, stderr=err, timeout=1800)
    report = {"module": module, "command": command, "exit": proc.returncode,
              "source_sha256": hashlib.sha256(filename.read_bytes()).hexdigest(),
              "olean_sha256": hashlib.sha256(output.read_bytes()).hexdigest() if output.exists() else None}
    (results / (module + ".json")).write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(json.dumps(report), flush=True)
    if proc.returncode:
        for channel in ("stdout", "stderr"):
            print((results / (module + "." + channel)).read_text(encoding="utf8", errors="replace")[-2200:], file=sys.stderr)
        raise SystemExit(proc.returncode)

# The public commit contains the five new reductions. Stage and compile their exact
# bytes if the twenty-file stock replay was already running on a different host.
for item in index["files"]:
    path = item["path"]
    if path.startswith("reductions/"):
        original = canonical / path
        if hashlib.sha256(original.read_bytes()).hexdigest() != item["source_sha256"]:
            raise ValueError("Changed reduction: " + path)
        name = "R_" + original.stem.replace(".", "_") + ".lean"
        shutil.copyfile(original, formal / "OMAReductions" / name)
imports = [line.split(" ", 1)[1] for line in
           (worker / "publication/ExactEndpointCounts.lean").read_text(encoding="utf8").splitlines()
           if line.startswith("import ")]
with (results / "reduction-build.stdout").open("wb") as out, (results / "reduction-build.stderr").open("wb") as err:
    subprocess.run(["lake", "build", *imports], cwd=formal, stdout=out, stderr=err, check=True, timeout=1200)

compile_module("W844EndpointCounts", (worker / "publication/ExactEndpointCounts.lean").read_text(encoding="utf8"))
root = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1"
parts = ("H1", "H2", "H3.R1.H1", "H3.R1.H2", "H3.R1.H3", "H3.R1.H4", "H4")
imports, proofs, inventory = [], [], []
for i, suffix in enumerate(parts, 1):
    path = "proofs/" + root + "." + suffix + ".lean"
    data = (canonical / path).read_bytes()
    entry = records[path]
    if hashlib.sha256(data).hexdigest() != entry["source_sha256"]:
        raise ValueError("Physical proof differs from original: " + path)
    lines = data.decode("utf8").splitlines(keepends=True)
    last_import = max(n for n, line in enumerate(lines) if line.startswith("import "))
    if any(line.strip() and not line.startswith("import ") for line in lines[:last_import]):
        raise ValueError("Unexpected non-import in the module header: " + path)
    body = "".join(lines[last_import + 1:])
    if body.count("theorem OMA.solution :") != 1 or "_root_" in body:
        raise ValueError("Source cannot be safely namespace-wrapped: " + path)
    namespace = "W844.Physical.P" + str(i)
    module = "W844PhysicalEndpoint" + str(i)
    scoped = "".join(lines[:last_import + 1])+"\nnamespace "+namespace+"\n"+body+"\nend "+namespace+"\n"
    compile_module(module, scoped)
    imports.append("import " + module)
    proofs.append(namespace + ".OMA.solution")
    inventory.append({"path": path, "blob": entry["source_git_blob"], "original_sha256": entry["source_sha256"],
                      "scoped_sha256": hashlib.sha256(scoped.encode()).hexdigest()})
joined = "\n".join(["import W844EndpointCounts", *imports, "", "namespace W844.Physical",
    "theorem fourth : Nat.primeCounting 11092009835083 = 382482495196 :=",
    "  W844.EndpointCounts.fromIntervals3", *["    "+name for name in proofs], "end W844.Physical", "",
    "#print axioms W844.Physical.fourth", ""])
compile_module("W844PhysicalFourth", joined)
log = (results / "W844PhysicalFourth.stdout").read_text(encoding="utf8")
if "W844.Physical.fourth" not in log or "sorryAx" in log:
    raise RuntimeError("Missing or unapproved axiom report")
(results / "sources.json").write_text(json.dumps(inventory, indent=2)+"\n", encoding="utf8")
