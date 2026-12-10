"""Quote pure generated certificate data, then verify it independently in Lean's kernel."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--capsule", required=True, type=Path)
parser.add_argument("--checked-helper", required=True, type=Path)
parser.add_argument("--encoding-helper", required=True, type=Path)
parser.add_argument("--fixture", required=True, type=Path)
args = parser.parse_args()
for key in ["capsule", "checked_helper", "encoding_helper", "fixture"]:
    setattr(args, key, getattr(args, key).resolve())
raw = args.capsule.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
capsule = json.loads(raw)
sources = Path("composition-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    data = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(data).hexdigest() == entry["sha256"]
    (sources / name).write_bytes(data)
sys.path.insert(0, str(sources))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
for module in ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed",
               "TailCatalogue", "PackedCert", "AllProgramCore"]:
    rec = json.loads((Path("base-oleans") / (module + ".json")).read_text())
    assert rec["status"] == "VERIFIED"
    assert rec["source_sha256"] == capsule["files"][module + ".lean"]["sha256"]
    assert rec["formal"] == pinned_programs.FORMAL
    assert rec["mathlib"] == pinned_programs.MATHLIB
    assert rec["lean"].startswith("Lean (version 4.33.1,")
    assert pinned_programs.sha(Path("base-oleans") / (module + ".stdout")) == rec["stdout_sha256"]
    for name, digest in rec["objects"].items():
        assert Path(name).name == name
        obj = Path("base-oleans") / name
        assert pinned_programs.sha(obj) == digest
        shutil.copy2(obj, name)
for module, source in [("ClassifierChecked", args.checked_helper),
                       ("CertificateEncoding", args.encoding_helper)]:
    pinned_programs.compile_module(module, source, results, timeout=180)
    shutil.copy2(source, results / (module + ".lean"))
fixture = json.loads(args.fixture.read_text())
assert fixture["nodes"] == 255 and fixture["subtree_start"] == 7521
assert fixture["remaining_fuel"] == 79 and fixture["mask"] == 4459
state, fuel = fixture["source_state"], fixture["remaining_fuel"]
build = (f"Program.build allModelAt {fuel} benchmarkState.adjP benchmarkState.adjL "
         "benchmarkState.forbP benchmarkState.forbL")
outcomes = []
for module, representation, split_depth in [
    ("QuotedPackedKernel", "packed", 0),
    ("QuotedChunksKernel", "chunks", 0),
    ("QuotedChunksAux4", "chunks", 4),
]:
    lines = ["import CertificateEncoding", "import ClassifierChecked", "",
             "namespace Cage70.Checker", "open CageWitness.Examples _root_.Cage70.Checker.Composition", "",
             f"def benchmarkState : InputState := {state}"]
    if representation == "packed":
        lines += [f"def benchmarkData : Nat := eval% (packed ({build}))",
                  f"def benchmarkCert : Cert := (decodeCert (fun _ => defaultWitness) noRef {fuel} benchmarkData).1"]
    else:
        lines += [f"def benchmarkData : List Nat := eval% (chunks ({build}))",
                  f"def benchmarkCert : Cert := fromChunks {fuel} benchmarkData"]
    lines += ["", "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
              "theorem benchmark : checkSeed b c benchmarkCert benchmarkState = true := by"]
    if split_depth:
        lines += ["  unfold checkSeed", f"  iterate {split_depth}",
                  "    all_goals",
                  "      first",
                  "      | apply Composition.andTrue",
                  "      | (unfold check; apply Composition.andTrue)",
                  "      | skip",
                  "  fail_if_success guard_goal_nums 1",
                  "  all_goals as_aux_lemma => decide +kernel"]
    else:
        lines += ["  decide +kernel"]
    lines += ["", "theorem benchmarkHasCertificate :",
              "    Cage70.Checked.HasCertificate (checkSeed b c) benchmarkState :=",
              "  ⟨benchmarkCert, benchmark⟩",
              "#print axioms benchmark", "#print axioms benchmarkHasCertificate", "",
              "end Cage70.Checker", ""]
    source = results / (module + ".lean")
    source.write_text("\n".join(lines))
    started = time.monotonic()
    try:
        pinned_programs.compile_module(module, source, results, timeout=600)
        status, detail = "VERIFIED", None
    except Exception as failure:
        status, detail = "INCOMPLETE", str(failure)
    row = {"module": module, "status": status, "seconds": time.monotonic() - started,
           "source_sha256": pinned_programs.sha(source), "source_bytes": source.stat().st_size,
           "nodes": 255, "subtree_start": 7521, "representation": representation,
           "split_depth": split_depth, "detail": detail}
    outcomes.append(row)
    print(json.dumps(row), flush=True)
    (results / "comparison.json").write_text(json.dumps({
        "session_id": "sess-20261210-0059-a615", "worker_commit": os.getenv("GITHUB_SHA"),
        "lean": version, "formal": pinned_programs.FORMAL, "mathlib": pinned_programs.MATHLIB,
        "fixture": fixture, "outcomes": outcomes,
        "scope": "Pure native certificate generation supplies only literal Nat data. The standard semantic checker and kernel independently verify each quoted certificate; no correctness of the generator is assumed.",
        "boundary": "The diagnostic encoder covers this negative-only subtree. A production encoder for positive witnesses is a separate obligation."
    }, indent=2) + "\n")
assert any(row["status"] == "VERIFIED" for row in outcomes)
