"""Independently replay two ordinary arithmetic forms for the signed W843 H4 file."""
import hashlib
import json
from pathlib import Path
import re
import runpy

here = Path(__file__).resolve().parent
context = runpy.run_path(str(here.parent / "verification/check_mass_bridge.py"))
formal, result, lake, run = (context[k] for k in ("formal", "result", "lake", "run"))
shorten = runpy.run_path(str(here / "shorten_arithmetic.py"))
name = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H4"
registered = "OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H4"
original = (context["upstream"] / "proofs" / (name + ".lean")).read_bytes()
blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
if blob != "32548b70f6d43840966d134c91b5f1ae5d2d7e27":
    raise ValueError("The signed H4 input changed")
source = original.decode()
sites = shorten["candidates"](source)
if len(sites) != 116 or len({s["sha256"] for s in sites}) != len(sites):
    raise ValueError("Unexpected proof-site manifest")
report = {"worker": context["report"]["worker"], "upstream": context["report"]["fork"],
          "mathlib": context["report"]["mathlib"], "lean": context["report"]["lean"],
          "original_git_blob": blob, "original_bytes": len(original), "sites": sites}
trace = formal / "W843ArithmeticProbe.lean"
clean = formal / "W843Arithmetic.lean"
audit = formal / "W843ArithmeticAudit.lean"
opts = ["-j1", "-DautoImplicit=true", "-DrelaxedAutoImplicit=true"]
try:
    trace.write_bytes(shorten["render"](source, sites).encode())
    out = run([lake, "env", "lean", *opts, trace], formal, "arithmetic-calibration")
    keep = shorten["approved"](out, sites)
    report["candidate_sha256"] = sorted(keep)
    clean.write_bytes(shorten["render"](source, sites, verified=keep).encode())
    lib = formal / ".lake/build/lib/lean/W843Arithmetic.olean"
    lib.parent.mkdir(parents=True, exist_ok=True)
    run([lake, "env", "lean", *opts, "-o", lib, clean], formal, "arithmetic-clean")
    audit.write_bytes(("import W843Arithmetic\nexample : " + registered +
                       " := OMA.solution\n#print axioms OMA.solution\n").encode())
    out = run([lake, "env", "lean", "-j1", "-DautoImplicit=false", audit], formal, "arithmetic-type-and-axioms")
    match = re.search(r"OMA.solution' depends on axioms:\s*\[([^\]]*)\]", out)
    if not match:
        raise ValueError("No axiom report")
    axioms = {s.strip() for s in match[1].split(",")}
    if not axioms <= context["kernel"]["ALLOWED"]:
        raise ValueError("Unexpected axiom in checked proof")
    raw = clean.read_bytes()
    (result / (name + ".lean")).write_bytes(raw)
    report.update(axioms=sorted(axioms), exit=0, clean_sha256=hashlib.sha256(raw).hexdigest(),
                  clean_bytes=len(raw), bytes_saved=len(original)-len(raw), checked_type=registered)
finally:
    report["steps"] = context["report"]["steps"]
    (result / "arithmetic-receipt.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
