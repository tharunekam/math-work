"""Exact degree-26 census with independent verification of every rejection."""
import csv
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys

out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
src = Path(__file__).resolve().parents[1] / "quadratic-census"
model = "0x1b"
for name in ("subfield_sieve", "two_slice", "replay", "full_collision"):
    subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                    str(src / (name + ".cpp")), "-o", str(out / name)], check=True)
with (out / "base.csv").open("w") as destination:
    subprocess.run([str(out / "subfield_sieve"), "13", model], check=True, stdout=destination)
subprocess.run([sys.executable, str(src / "check_base.py"), "13", model, str(out / "base.csv")], check=True)
subprocess.run([sys.executable, str(src / "stream_projection.py"), "13", model, "auto",
                str(out / "base.csv"), str(out / "two_slice"), str(out / "replay"), str(out)], check=True)
with (out / "residual.tsv").open("w") as destination:
    subprocess.run([sys.executable, str(src / "nonstandard.py"), "13", str(out / "survivors.csv")],
                   check=True, stdout=destination)
# Each sampled collision is replayed at six distinct full-field elements.
# If a smaller sample omits any pair, try the larger sample on those pairs.
inventory = (out / "residual.tsv").read_text().splitlines()
pending = list(inventory)
witnesses = []
for sample in (131072, 524288, 1048576):
    if not pending:
        break
    (out / "pending.tsv").write_text("\n".join(pending) + "\n")
    with (out / "sample.csv").open("w") as destination:
        subprocess.run([str(out / "full_collision"), "13", model, str(out / "pending.tsv"),
                        str(sample), "0"], check=True, stdout=destination)
    with (out / "sample.csv").open() as source:
        table = csv.DictReader(source)
        fields = table.fieldnames
        found = [r for r in table if r["status"] == "6"]
    witnesses.extend(found)
    solved = {(int(row["s"]), int(row["r"])) for row in found}
    pending = [line for line in pending
               if tuple(map(int, line.split()[:2])) not in solved
               and tuple(map(int, line.split()[3:])) not in solved]
assert not pending, f"unresolved residuals: {len(pending)}"
with (out / "final.csv").open("w", newline="") as destination:
    writer = csv.DictWriter(destination, fieldnames=fields, lineterminator="\n")
    writer.writeheader()
    writer.writerows(witnesses)
subprocess.run([sys.executable, str(src / "check_final.py"), "13", model,
                str(out / "residual.tsv"), str(out / "final.csv")], check=True)
with (out / "survivors.csv").open() as source:
    survivors = {(int(row["subfield"]), int(row["torus"])) for row in csv.DictReader(source)}
remaining = survivors - {tuple(map(int, row.split()[:2])) for row in inventory}
assert len(remaining) == 25
q = 2**13
inverse_base = min((-(1<<j)) % (q-1) for j in range(13))
base_shift = next(j for j in range(13) if (-(1 << j)) % (q-1) == inverse_base)
inverse_rotation = pow(1 << base_shift, -1, q+1)
pinned = {min((r*inverse_rotation) % (q+1), (-r*inverse_rotation) % (q+1))
          for s, r in remaining if s == inverse_base}
assert pinned == {1}, sorted(remaining)
order = q*q-1
phi = (8191-1)*(3-1)*(2731-1)
assert 8191*3*2731 == order and all(math.gcd(order, d)==1 for d in [1, order-1])
report = json.loads((out / "stream-result.json").read_text())
result = {"degree": 26, "count": 25, "all_unit_orbits": phi // 26,
          "projected_orbits": report["normalized_rows"], "two_slice_survivors": len(survivors),
          "nonstandard_orbits": len(inventory), "reciprocal_witnesses": len(witnesses),
          "inverse_base_normalized": inverse_base,
          "torus_at_base_minus_one_up_to_sign": sorted(pinned), "slice_sha256": report["slice_sha256"],
          "sha256": {name: hashlib.sha256((out/name).read_bytes()).hexdigest()
                     for name in ("base.csv", "survivors.csv", "residual.tsv", "final.csv")}}
(out / "RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
