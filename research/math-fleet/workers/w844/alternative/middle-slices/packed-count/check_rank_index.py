"""Check the bounded rank modules and preserve their full Lean output."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
RESULT = Path(sys.argv[1]).resolve()
FORMAL = Path.cwd()
OUT = FORMAL / "OMAReductions"
OUT.mkdir(exist_ok=True)
RESULT.mkdir(exist_ok=True)
MANIFEST = json.loads((ROOT / "rank-index-input.json").read_text(encoding="utf-8"))
ENV = dict(os.environ)
ENV["LEAN_PATH"] = str(FORMAL) + os.pathsep + ENV.get("LEAN_PATH", "")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(arguments):
    begin = time.monotonic()
    try:
        proc = subprocess.run(arguments, env=ENV, capture_output=True, timeout=480)
    except subprocess.TimeoutExpired as exc:
        return {"command": arguments, "seconds": round(time.monotonic()-begin, 3), "exit": 124,
                "stdout": (exc.stdout or b"").decode("utf-8", errors="replace"),
                "stderr": (exc.stderr or b"").decode("utf-8", errors="replace"),
                "reason": "private module compilation exceeded 480 seconds"}
    return {"command": arguments, "seconds": round(time.monotonic()-begin, 3), "exit": proc.returncode,
            "stdout": proc.stdout.decode("utf-8", errors="replace"), "stderr": proc.stderr.decode("utf-8", errors="replace")}


receipt = {"worker": os.environ["GITHUB_SHA"], "source_ref": MANIFEST["source_ref"],
           "formal": os.environ["FCPIN"], "mathlib": os.environ["MATHPIN"],
           "compiler": run(["lean", "--version"]), "files": []}
accepted = {}
for entry in MANIFEST["modules"]:
    source = (ROOT / entry["source"]).read_bytes()
    git_id = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    assert git_id == entry["git_blob"], entry["source"]
    record = {**entry, "sha256": hashlib.sha256(source).hexdigest(), "accepted": False}
    receipt["files"].append(record)
    failed = [dep for dep in entry["deps"] if not accepted.get(dep)]
    if failed:
        record["skipped_after"] = failed
    else:
        target = OUT / (entry["module"] + ".lean")
        if entry.get("transform") == "discard_registered_solution_and_numeric_checkpoint_tail":
            full = source.decode("utf-8")
            first, rest = full.split("\n", 1)
            assert first == "import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1"
            marker = "\nnamespace W844Interval4_1\n"
            assert rest.count(marker) == 1
            prefix = rest.split(marker, 1)[0] + "\nend\n"
            assert "OMAReductions." not in prefix and "OMA.solution" not in prefix
            assert prefix.count("end W844MiddleSlice4_1.PrimeOperands") == 1
            target.write_bytes(prefix.encode("utf-8"))
            record["derived_module_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
        else:
            shutil.copyfile(ROOT / entry["source"], target)
        args = ["lean", "-j1", "-M", "5200", "-o", str(target.with_suffix(".olean")), str(target)]
        record["compile"] = run(args)
        print(json.dumps(record["compile"], ensure_ascii=False), flush=True)
        if record["compile"]["exit"] == 0:
            audit = FORMAL / (entry["module"] + "Audit.lean")
            audit.write_text("import OMAReductions." + entry["module"] + "\n" +
                             "\n".join("#print axioms " + d for d in entry["declarations"]) + "\n", encoding="utf-8")
            proof = run(["lean", "-j1", "-M", "5200", str(audit)])
            record["audit"] = proof
            print(json.dumps(proof, ensure_ascii=False), flush=True)
            reports = {}
            for name in entry["declarations"]:
                match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", proof["stdout"])
                if match:
                    reports[name] = sorted(a.strip() for a in match[1].split(",") if a.strip())
                elif "'" + name + "' does not depend on any axioms" in proof["stdout"]:
                    reports[name] = []
            record["axioms"] = reports
            record["accepted"] = (proof["exit"] == 0 and len(reports) == len(entry["declarations"])
                                  and all(set(axioms) <= ALLOWED for axioms in reports.values()))
    accepted[entry["source"]] = record["accepted"]
    (RESULT / "rank-index-receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
sys.exit(0 if all(accepted.values()) else 1)
