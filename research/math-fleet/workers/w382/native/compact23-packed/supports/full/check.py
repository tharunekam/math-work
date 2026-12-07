"""Compile all extremal boards in the full 90-site interval in the ordinary Lean kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess

here = Path(__file__).resolve().parent
worker = here.parents[3]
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
replayed = subprocess.check_output(["node", str(here/"write-sources.mjs"), str(build)], text=True)
print("W382_FULL_SIXTEEN_GEOMETRY", replayed, flush=True)
geometry = json.loads(replayed)
assert geometry["replay"] == {"rows":1305,"hits":14,"splits":2313,"caps":2300,"words":14}
assert geometry["batches"] == 113 and geometry["pairs"] == 132 and geometry["total_optimum"] == 38
lean = native["toolchain"]()
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and native["KERNEL"] in version
base = worker / "census/sparse-midpoint/Sparse33Logic.lean"
shutil.copyfile(base, build / base.name)
shutil.copyfile(here / "FullSixteen.lean", build / "FullSixteen.lean")
report = {"commit": head("current"), "run": os.environ["GITHUB_RUN_ID"], "version": version,
          "geometry": geometry, "modules": {}}
records = json.loads((here/"sources.json").read_bytes())
for module in ["Sparse33Logic","FullSixteen"]:
    native["compile_module"](lean,module,[],report)
for row in records:
    module = row["module"]
    assert sha256((build/(module+".lean")).read_bytes()).hexdigest() == row["sha256"]
    names = [] if module != "FullSixteenCoverComplete" else [
        "Erdos142Interval90.SixteenFull." + n for n in
        ("covered","sharp_total","all_maximizers","sharp_half_sizes","inventory","realizes")]
    native["compile_module"](lean,module,names,report)
assert len(report["modules"]["FullSixteenCoverComplete"]["axioms"]) == 6
print("W382_FULL_SIXTEEN_KERNEL", json.dumps({"commit":report["commit"],"compiler":version,
  "modules":len(report["modules"]),"axioms":report["modules"]["FullSixteenCoverComplete"]["axioms"],
  "exit_status":0}), flush=True)
