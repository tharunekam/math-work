"""Check the half-field lifting theorem against the registered A401119 definition."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess

base = Path(os.environ["GITHUB_WORKSPACE"])
packet = Path(__file__).resolve().parent
previous = base / "evidence/research/math-fleet/workers/w23/runs/20261204-a401119/formal"
algebra = packet.parent / "h4-output-degrees/split-specializations"
sources = base / "mersenne-transfer-modules"
results = base / "mersenne-transfer-results"
sources.mkdir(exist_ok=True)
results.mkdir(exist_ok=True)
statement = base / "checker/statements/oeis-a401119.lean"
expected = "dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737"
if hashlib.sha256(statement.read_bytes()).hexdigest() != expected:
    raise ValueError("Unexpected canonical statement")
files = [(statement, "OMAStatements/S_oeis_a401119.lean")]
for module in ["FiberScaling", "Subfield", "AbsoluteArtinSchreier", "ModelBridge"]:
    files.append((previous / (module + ".lean"), "FleetResearch/W23/A401119/" + module + ".lean"))
files.extend((algebra / name, name) for name in ["FoldedMersenne.lean", "SixFromSlopes.lean"])
files.append((packet / "CanonicalRunTransfer.lean", "CanonicalRunTransfer.lean"))
for name in ["MersenneSlopes","MersenneSlopeImage","MersennePrincipalMinors","MersenneDetDegree",
             "MersenneDetRoots","MersenneIntervalCycle","MersenneCycleMinor","MersenneLinearColumns","MersenneCompleteSlopes"]:
    src=base / "evidence/research/math-fleet/workers/w104/runs/h4-minpoly-diagnostic/inputs/FleetResearch/W104/A401119" / (name+".lean")
    files.append((src,"FleetResearch/W104/A401119/"+name+".lean"))
files.append((packet / "CanonicalAllRuns.lean", "CanonicalAllRuns.lean"))
env = os.environ.copy()
existing = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
env["LEAN_PATH"] = os.pathsep.join([str(sources), *existing])
records = []
for source, name in files:
    path = sources / name
    path.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(source, path)
    output = path.with_suffix(".olean")
    proc = subprocess.run(["lean", "-j1", "-o", str(output), str(path)], cwd=sources,
                          env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = proc.stdout
    (results / (path.stem + ".log")).write_text(log)
    warnings = [s for s in log.splitlines() if "warning:" in s]
    if source == statement:
        allowed = f"{path}:33:8: warning: declaration uses `sorry`"
        warnings = [s for s in warnings if s != allowed]
    audits = [s for s in log.splitlines() if "depends on axioms:" in s or "does not depend on any axioms" in s]
    ok = proc.returncode == 0 and output.is_file() and output.stat().st_size > 0
    ok = ok and not warnings and "error:" not in log and "sorryAx" not in log
    for audit in audits:
        if "depends on axioms:" in audit:
            found = set(audit.rsplit("[", 1)[1].rstrip("]").split(", "))
            ok = ok and found <= {"propext", "Quot.sound", "Classical.choice"}
    if name == "CanonicalRunTransfer.lean":
        ok = ok and len(audits) == 1 and "canonical_six_of_collision" in audits[0]
    if name == "CanonicalAllRuns.lean":
        ok = ok and len(audits) == 1 and "canonical_six_all_runs" in audits[0]
    records.append(dict(module=name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                        exit_code=proc.returncode, accepted=ok, axioms=audits))
    print(name, "accepted" if ok else "failed", flush=True)
    if not ok:
        print(log[-12000:], flush=True)
        break
accepted = len(records) == len(files) and all(r["accepted"] for r in records)
(results / "receipt.json").write_text(json.dumps(dict(commit=os.environ["GITHUB_SHA"],
    goal="6 <= diffUnif (m+m) (2^t-1) for 3 <= t and t+2 <= 2*m",
    accepted=accepted, records=records), indent=2) + "\n")
raise SystemExit(0 if accepted else 1)
