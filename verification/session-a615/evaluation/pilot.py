"""Compare safe kernel strategies on one immutable existing search subtree."""
import argparse
from array import array
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--capsule", required=True, type=Path)
parser.add_argument("--checked-helper", required=True, type=Path)
args = parser.parse_args()
args.checked_helper = args.checked_helper.resolve()
capsule_bytes = args.capsule.read_bytes()
assert hashlib.sha256(capsule_bytes).hexdigest() == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
capsule = json.loads(capsule_bytes)
sources = Path("pilot-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    content = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(content).hexdigest() == entry["sha256"]
    (sources / name).write_bytes(content)
sys.path.insert(0, str(sources))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
for module in ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed",
               "TailCatalogue", "PackedCert", "AllProgramCore"]:
    receipt = json.loads((Path("base-oleans") / (module + ".json")).read_text())
    assert receipt["status"] == "VERIFIED"
    assert receipt["source_sha256"] == capsule["files"][module + ".lean"]["sha256"]
    assert receipt["formal"] == pinned_programs.FORMAL
    assert receipt["mathlib"] == pinned_programs.MATHLIB
    assert receipt["lean"].startswith("Lean (version 4.33.1,")
    for name, expected in receipt["objects"].items():
        assert Path(name).name == name
        source = Path("base-oleans") / name
        assert pinned_programs.sha(source) == expected
        shutil.copy2(source, name)
solver = sources / "sym_search"
subprocess.run(["c++", "-std=c++17", "-O3", str(sources / "sym_search.cpp"),
                "-o", str(solver)], check=True)
trace = sources / "mask-4459"
generation = subprocess.run([str(solver), "4459", "0", str(trace)],
                            capture_output=True, text=True, check=True)
counts = json.loads(generation.stdout)
assert counts["nodes"] == 11247 and counts["models"] == 0 and counts["complete"]
shards = sources / "shards"
subprocess.run([sys.executable, str(sources / "program_shards.py"), "4459",
                str(trace.with_suffix(".tokens")), str(shards), "--classifier",
                str(sources / "ClassifierSym.lean"), "--leaf", "255", "--bundle", "4096"], check=True)
tokens = array("H")
tokens.frombytes(trace.with_suffix(".tokens").read_bytes())
if sys.byteorder != "little":
    tokens.byteswap()
spans = [0] * len(tokens)
for index in range(len(tokens) - 1, -1, -1):
    spans[index] = 1 if tokens[index] < 70 or tokens[index] >= 32768 else (
        1 + spans[index + 1] + spans[index + 1 + spans[index + 1]]
    )
pattern = re.compile(
    r"def (m4459s(\d+)) : InputState := ([^\n]+)\n"
    r"theorem \1Ok : programAt (\d+) \1 = true := by rfl"
)
leaves = []
for path in sorted(shards.glob("M4459B*.lean")):
    for match in pattern.finditer(path.read_text()):
        name, start, state, fuel = match.groups()
        leaves.append((spans[int(start)], name, int(start), state, int(fuel)))
nodes, name, start, state, fuel = max(leaves)
assert 1 < nodes <= 255

def literal_certificate(index):
    token = tokens[index]
    if token < 35:
        return f"(Cert.deadPoint {token})"
    if token < 70:
        return f"(Cert.deadLine {token - 35})"
    assert token < 32768
    head, line = divmod(token - 70, 35)
    symmetry, point = divmod(head, 35)
    yes = index + 1
    no = yes + spans[yes]
    yes_term = literal_certificate(yes)
    no_term = literal_certificate(no)
    if symmetry == 0:
        return f"(Cert.split {point} {line} {yes_term} {no_term})"
    return f"(Cert.symSplit {point} {line} {symmetry} {yes_term} {no_term})"

certificate = literal_certificate(start)
pinned_programs.compile_module("ClassifierChecked", args.checked_helper, results, timeout=180)
shutil.copy2(args.checked_helper, results / "ClassifierChecked.lean")
outcomes = []
for module, node_limit, tactic, cbv_limit in [
    ("ExplicitKernel", 255, "decide +kernel", None),
    ("ExplicitCbvExtended", 255, "cbv", 10000000),
    ("ExplicitCbvSmall", 31, "cbv", None),
]:
    nodes, name, start, state, fuel = max(row for row in leaves if row[0] <= node_limit)
    certificate = literal_certificate(start)
    explicit = True
    lines = ["import AllProgramCore", "import ClassifierChecked", "",
             "namespace Cage70.Checker", "open CageWitness.Examples",
             f"def benchmarkState : InputState := {state}"]
    if explicit:
        lines.append(f"def benchmarkCert : Cert := {certificate}")
    proposition = "checkSeed b c benchmarkCert benchmarkState = true" if explicit else (
        f"programAt {fuel} benchmarkState = true"
    )
    lines += ["", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in"]
    if cbv_limit is not None:
        lines.append(f"set_option cbv.maxSteps {cbv_limit} in")
    lines.append(f"theorem benchmark : {proposition} := by {tactic}")
    if explicit:
        lines += ["", "theorem benchmarkHasCertificate :",
                  "    Cage70.Checked.HasCertificate (checkSeed b c) benchmarkState :=",
                  "  ⟨benchmarkCert, benchmark⟩",
                  "#print axioms benchmarkHasCertificate"]
    lines += ["#print axioms benchmark", "", "end Cage70.Checker", ""]
    source = results / (module + ".lean")
    source.write_text("\n".join(lines))
    started = time.monotonic()
    try:
        pinned_programs.compile_module(module, source, results, timeout=600)
        status = "VERIFIED"
        detail = None
    except Exception as failure:
        status = "INCOMPLETE"
        detail = str(failure)
    outcomes.append({"module": module, "status": status, "seconds": time.monotonic() - started,
                     "source_sha256": pinned_programs.sha(source), "detail": detail, "nodes": nodes,
                     "subtree_start": start, "remaining_fuel": fuel, "cbv_max_steps": cbv_limit})
    print(json.dumps(outcomes[-1]), flush=True)
    (results / "comparison.json").write_text(json.dumps({
        "session_id": "sess-20261210-0059-a615", "worker_commit": os.getenv("GITHUB_SHA"),
        "lean": version, "mask": 4459, "phase": "explicit-certificate-followup",
        "outcomes": outcomes,
        "scope": "Each theorem checks the same original subtree state. Explicit variants certify the stored action tree without recomputing the search strategy."
    }, indent=2) + "\n")
assert any(row["status"] == "VERIFIED" and row["module"].startswith("Explicit") for row in outcomes)
