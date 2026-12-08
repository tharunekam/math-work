"""Check the physical W843 source in one native Lean module with the exact target."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
sys.stderr.reconfigure(encoding="utf-8", errors="backslashreplace")
kind = sys.argv[1]
here = Path(__file__).resolve().parent
root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
result = root / "receipt"
result.mkdir(exist_ok=True)
assembler = runpy.run_path(str(here.parent / "analytic/assemble_original.py"))
archive = (root / "original-objects/research/math-fleet/workers/w843/verification"
           "/analytic-complete-47722743205/reconstruction/full-sources.zip")
record = {"worker": os.environ["GITHUB_SHA"], "original_archive": assembler["SOURCE_HASH"],
          "kernel": "PENDING", "kind": kind}
try:
    inventory = assembler["generate"](archive, result / "proofs")
    record.update(inventory[kind])
    immutable = (here / "single-file-original/proofs" / record["filename"]).read_bytes()
    if immutable != (result / "proofs" / record["filename"]).read_bytes():
        raise ValueError("Regenerated source differs from committed canonical candidate")
    record["ordinary_lint_limit_bytes"] = 524288
    record["excess_bytes"] = max(0, record["source_bytes"] - 524288)
    # The two files have different canonical imports. Compile each from a fresh job.
    context = runpy.run_path(str(here / "check_mass_bridge.py"))
    formal, lake, run = (context[key] for key in ("formal", "lake", "run"))
    record.update({key: context["report"][key] for key in ("lean", "mathlib", "formal", "fork")})
    binary = (result / "proofs" / record["filename"]).read_bytes()
    name = "W843Flat" + kind.capitalize()
    source = formal / (name + ".lean")
    source.write_bytes(binary)
    lib = formal / ".lake/build/lib/lean"
    lib.mkdir(parents=True, exist_ok=True)
    record["started"] = dt.datetime.now(dt.timezone.utc).isoformat()
    command = [lake, "env", "lean", "-j1", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-o", lib / (name + ".olean"), source]
    record["command"] = list(map(str, command))
    run(command, formal, "single-" + kind)
    audit = formal / ("Audit" + name + ".lean")
    audit.write_bytes(("import " + name + "\n#print axioms OMA.solution\n").encode())
    out = run([lake, "env", "lean", "-j1", audit], formal, "axioms-" + kind)
    match = re.search(r"OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", out)
    if not match:
        raise ValueError("Missing standard axiom receipt")
    record["axioms"] = sorted(v.strip() for v in match[1].split(","))
    if not set(record["axioms"]) <= context["kernel"]["ALLOWED"]:
        raise ValueError("Unexpected axiom")
    record["kernel"] = "ACCEPTED"
    record["exit_status"] = 0
finally:
    record["finished"] = dt.datetime.now(dt.timezone.utc).isoformat()
    (result / ("single-" + kind + ".json")).write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, ensure_ascii=True), flush=True)
