#!/usr/bin/env python3
"""Run the fixed all-mode emitter, then add the heaviest bounded pilot."""
import argparse, hashlib, json, subprocess, sys
from pathlib import Path
BASE = "08a75da3d5a2ef58f2d72931063634e9514764c9db260814d472e9e5d3d98a49"
NS = "Packing35.CatalogRupReview"
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
    p = argparse.ArgumentParser()
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    base = Path(__file__).resolve().with_name("build_certificate.py")
    assert sha(base) == BASE, "Base generator identity changed"
    subprocess.run([sys.executable, "-I", str(base), "--archive", str(a.archive),
        "--output", str(a.output), "--mode", "all", "--chunk", "256", "--group", "8"],
        check=True, timeout=90)
    path = a.output / "GENERATION.json"
    g = json.loads(path.read_text())
    assert g["mode"] == "all" and len(g["chunks"]) == 78
    pilot = max(g["chunks"], key=lambda c: c["hints"])
    assert (pilot["start"],pilot["count"],pilot["hints"]) == (16384,256,35674)
    text = ("import CatalogDatabase35\nset_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 1000000000\nnamespace " + NS + "\n"
        "theorem pilot_heaviest : Packing35.CatalogRupCore.scan "
        "(step catalogDB catalogHints) 72903 256 = true := by\n"
        "  decide +kernel\n#print axioms pilot_heaviest\nend " + NS + "\n")
    output = a.output / "CatalogPilot35.lean"
    output.write_text(text)
    g["files"][output.name] = {"bytes": output.stat().st_size, "sha256": sha(output)}
    g["ordered_modules"].insert(8,"CatalogPilot35")
    g["required_reports"].insert(4,NS+".pilot_heaviest")
    g.update(mode="all_with_pilot",pilot=pilot,base_generator_sha256=BASE,
             full_generator_sha256=sha(__file__))
    path.write_text(json.dumps(g,indent=2)+"\n")
    print(json.dumps({"mode":g["mode"],"pilot":pilot,"modules":len(g["ordered_modules"]),
                      "reports_without_core":len(g["required_reports"]),"kernel_checked":False}))
if __name__ == "__main__": main()
