"""Reproduce the complete degree-28 or degree-32 census in a supplied output directory."""
import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("degree", type=int, choices=(28, 32))
parser.add_argument("output", type=Path)
args = parser.parse_args()
m = args.degree // 2
low = {14: "0x443", 16: "0x2d"}[m]
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=True)
src = Path(__file__).resolve().parent


def run(args, output=None):
    if output is None:
        subprocess.run(args, check=True)
    else:
        with (out/output).open("w") as destination:
            subprocess.run(args, stdout=destination, check=True)


for name in ("subfield_sieve", "two_slice", "replay", "norm_collision"):
    run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
         str(src/(name+".cpp")), "-o", str(out/name)])
run([out/"subfield_sieve", str(m), low], "base.csv")
run([sys.executable, src/"check_base.py", str(m), low, out/"base.csv"])
extra = []
if m == 14:
    run([out/"subfield_sieve", "4", "0x3"], "base4.csv")
    run([sys.executable, src/"check_base.py", "4", "0x3", out/"base4.csv"])
    extra = ["--projection", "4", out/"base4.csv"]
run([sys.executable, src/"stream_projection.py", str(m), low, "auto",
     out/"base.csv", out/"two_slice", out/"replay", out, *extra])
run([sys.executable, src/"nonstandard.py", str(m), out/"survivors.csv"], "residual.tsv")
run([out/"norm_collision", str(m), low, out/"residual.tsv"], "final.csv")
run([sys.executable, src/"check_final.py", str(m), low, out/"residual.tsv", out/"final.csv"])
with (out/"survivors.csv").open() as source:
    survivors = list(csv.DictReader(source))
residual = (out/"residual.tsv").read_text().splitlines()
with (out/"final.csv").open() as source:
    witnesses = list(csv.DictReader(source))
count = len(survivors)-len(residual)
assert count == {14: 3, 16: 1}[m]
order = 2**(2*m)-1
phi = order
for p in {14:[3,5,29,43,113,127],16:[3,5,17,257,65537]}[m]:
    assert order % p == 0
    phi = phi//p * (p-1)
stream = json.loads((out/"stream-result.json").read_text())
result = {"degree":2*m, "count":count, "all_unit_exponents":phi,
          "all_unit_orbits":phi//(2*m), "projected_orbits":stream["normalized_rows"],
          "two_slice_survivors":len(survivors), "nonstandard_orbits":len(residual),
          "reciprocal_witnesses":len(witnesses), "slice_sha256":stream["slice_sha256"],
          "sha256":{name: hashlib.sha256((out/name).read_bytes()).hexdigest()
                    for name in ["base.csv","survivors.csv","residual.tsv","final.csv"]}}
(out/"RESULT.json").write_text(json.dumps(result, indent=2)+"\n")
print(json.dumps(result, indent=2))
