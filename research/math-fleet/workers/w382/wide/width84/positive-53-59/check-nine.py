"""Compile the endpoint dichotomy and preserve the exact four axiom reports."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess

here = Path(__file__).resolve().parent
worker = here.parents[2]
source = Path("loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
def head(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
assert head("current") == os.environ["GITHUB_SHA"]
assert head("loader") == "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
native = runpy.run_path(str(source))
assert native["blob"](source.read_bytes()) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
build, output = native["BUILD"], native["RESULT"]
build.mkdir(parents=True)
(output / "sources").mkdir(parents=True)
lean = native["toolchain"]()
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and native["KERNEL"] in version
base = worker / "census/sparse-midpoint/Sparse33Logic.lean"
shutil.copyfile(base, build / base.name)
module = here / "NineExteriorSites.lean"
shutil.copyfile(module, build / module.name)
names = ["Erdos142Interval90.NineExteriorSites." + n for n in ["forced","split","incompatible","all_iff"]]
audit = build / "NineSiteAudit.lean"
audit.write_text("import NineExteriorSites\nset_option pp.width 1000\n" +
                 "".join("#print axioms " + n + "\n" for n in names), encoding="utf-8")
report = {"commit": head("current"), "run": os.environ["GITHUB_RUN_ID"], "version": version, "modules": {}}
for name, exports in [("Sparse33Logic", []), ("NineExteriorSites", []), ("NineSiteAudit", names)]:
    native["compile_module"](lean, name, exports, report)
assert set(report["modules"]["NineSiteAudit"]["axioms"]) == set(names)
print("W382_NINE_SITE_KERNEL " + json.dumps(report), flush=True)
