"""Recompile the named consequences after an ordinary thirteen-archive geometric replay."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

ROOT = Path(os.environ["GITHUB_WORKSPACE"])
WORK = Path(os.environ["RUNNER_TEMP"])/"rebuilt"
PINNED = ROOT/"evidence"
DRIVER = ROOT/"driver"
PREFIX = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
sys.path.insert(0,str(PINNED/PREFIX))
from assemble_nine_ten import NAMES, RETAINED_SLOT
sys.path.insert(0, str(DRIVER/PREFIX))
from check_compiled_sources import compile_files

inputs = {
  "TriangularModels": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/finite/TriangularModels.lean",
    "8d7e36371ce9c5e493c43213f30042419755574b0035fb82c358ccf51f0ca1e1"
  ],
  "NineTenModels": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/finite/NineTenModels.lean",
    "ad49c28ed5ba494afe1514e731ae9d825be486776b37d93beb000939b6e27238"
  ],
  "FourDistanceWitness": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/finite/FourDistanceWitness.lean",
    "46468d86dd7f3f1b6c66c54c76a79a6e8acdc2c87e39d36d3e472828918e62e0"
  ],
  "FourDistanceMaximum": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/finite/FourDistanceMaximum.lean",
    "8f9dd157c562e3ecde5c31736c6eab335cc0f23029e1ee191aba10ad19f15a95"
  ],
  "FiveColourCatalogue": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/five-colour/FiveColourCatalogue.lean",
    "dd750f7153da6dc07732779918599954bc41149bbd8fd6f7bc303d9d9aed17bd"
  ],
  "OddRareMass": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/finite/OddRareMass.lean",
    "b6c0de2e9732c3957bb99886859371b15deb8aa1d97244272c1b26d8abc3c9f9"
  ],
  "FiveColourFrequency": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/five-colour/FiveColourFrequency.lean",
    "43a0fafb3a59ebb00d45b56fd93f9b44f4ea0702abdace11ff2f7e027faaa069"
  ],
  "NineClassifiedDistances": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/canonical-geometry/NineClassifiedDistances.lean",
    "3034fb2e938d25795220c8356d6f06874e5514a679f7746f47ef1feae5b5d590"
  ],
  "FiveColourSharpConditional": [
    "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/five-colour/FiveColourSharpConditional.lean",
    "f9429d615b3fa4687c82db334230cf069e13c33a052b3f4787e827887bfe355c"
  ]
}
baseline = {"OddRareMass","NineTenModels","TriangularModels","NineClassifiedDistances"}
sources = ROOT/"sharp-sources"
sources.mkdir()
for module,(relative,digest) in inputs.items():
    source = (PINNED if module in baseline else DRIVER)/relative
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise ValueError("source identity mismatch: "+str(source))
    shutil.copyfile(source,sources/(module+".lean"))
imports = [WORK]
for bank in NAMES:
    folder = WORK/bank
    imports.append(folder/"imports" if bank == RETAINED_SLOT else folder)
if len(imports) != 14 or not all(x.is_dir() for x in imports):
    raise ValueError("the consumer requires all thirteen provider roots")
imports.extend(Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p)
out = ROOT/"report"
compile_files(shutil.which("lean"),sources,imports,out,
              {key+".lean":rec[1] for key,rec in inputs.items()},list(inputs))
for name in inputs:
    shutil.copyfile(sources/(name+".lean"),out/(name+".lean"))
print("Ordinary kernel verified exact extremal theorem and separate conditional five-distance reduction.",flush=True)
