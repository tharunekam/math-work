"""Compile all 256 selected determinant obstructions into one catalogue soundness theorem."""
import argparse
import gzip
import json
import re
from pathlib import Path

from emit_pattern_certificate import emit_compact
from four_colour_kernel import HEADER

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("certificates", type=Path)
parser.add_argument("out", type=Path)
args = parser.parse_args()
base, out = args.certificates, args.out
out.mkdir(parents=True, exist_ok=True)
models = []
for line in (base / "models.tsv").read_text().splitlines():
    ident, tag, n, pattern = line.split()
    if int(ident) != len(models):
        raise ValueError("model IDs must be consecutive")
    models.append((tag, int(n), tuple(map(int, pattern))))
six = set(json.loads((base / "relaxed-nine-selected.json").read_text())["chosen_ids"])
chosen = {i for i, (tag, n, _) in enumerate(models)
          if tag == "F" and (n in (4, 5, 7) or (n == 6 and i in six))}
if len(models) != 5525 or len(six) != 21 or len(chosen) != 256:
    raise ValueError("unexpected obstruction catalogue")
selected = {(models[i][1], models[i][2]): i for i in chosen}
certificates = {}
for filename in ("four-colour-small.jsonl", "four-6.jsonl.gz"):
    opener = gzip.open if filename.endswith(".gz") else open
    with opener(base / filename, "rt") as data:
        for line in data:
            row = json.loads(line)
            ident = selected.get((row["n"], tuple(row["pattern"])))
            if ident is not None:
                if ident in certificates:
                    raise ValueError(f"duplicate certificate for {ident}")
                certificates[ident] = row
if set(certificates) != chosen:
    raise ValueError("missing geometric obstruction")

module_names = []
ids = sorted(chosen)
for start in range(0, len(ids), 8):
    name = f"ActualExclusions{start:03d}"
    module_names.append(name)
    lines = ["import AlgebraicCatalogue", HEADER, "set_option maxHeartbeats 2000000", ""]
    for ident in ids[start:start+8]:
        row = certificates[ident]
        proof = emit_compact(row)
        if not proof.startswith(HEADER):
            raise ValueError("unrecognized import header")
        for binder in ("hp", "hx"):
            symbol = rf"\b{binder}\b"
            if len(re.findall(symbol, proof)) == 1:
                proof = re.sub(symbol, "_" + binder, proof)
        lines.append(proof.removeprefix(HEADER))
        n, pattern = row["n"], row["pattern"]
        k = 1 + max(pattern)
        code = sum(c * 4**i for i, c in enumerate(pattern))
        ns = "Erdos132.CompactPattern.P" + "_".join(map(str, pattern))
        lines.extend(["namespace Erdos132.Coverage.AlgebraicCatalogue",
                      "open Erdos132.Coverage.Catalogue Erdos132.Coverage.Early Erdos132.PatternRestriction",
                      f"theorem actual{ident} : handled {ident} := by",
                      "  intro _", f"  change ¬ Realizable (packed {n} {code})",
                      f"  exact of_table (by decide : {k} ≤ 4) {code} {ns}.colours (by decide) {ns}.impossible",
                      "end Erdos132.Coverage.AlgebraicCatalogue",
                      f"#print axioms Erdos132.Coverage.AlgebraicCatalogue.actual{ident}", ""])
    (out / (name + ".lean")).write_text("\n".join(lines) + "\n")
(out / "exclusion-modules.txt").write_text("\n".join(module_names) + "\n")

lines = ["import " + name for name in module_names]
lines.extend(["namespace Erdos132.Coverage.AlgebraicCatalogue",
              "open Erdos132.Coverage.Catalogue Erdos132.Coverage.Early Erdos132.PatternRestriction",
              "set_option maxRecDepth 8192", "set_option maxHeartbeats 0", ""])
intervals = []
i = 0
while i < len(models):
    lo = i
    if i in chosen:
        i += 1
        name = f"one{lo}"
        lines.append(f"theorem {name} : Between handled {lo} {i} := single (p := handled) (i := {lo}) actual{lo}")
    else:
        while i < len(models) and i not in chosen and i - lo < 32:
            i += 1
        name = f"gap{lo}"
        lines.extend([f"theorem {name} : Between handled {lo} {i} := skipped",
                      f"  (block (fun j => ReducedExcluded.excluded (numbered j) = false) {lo} {i-lo} (by decide))"])
    intervals.append((lo, i, name))
while len(intervals) > 1:
    next_intervals = []
    for i in range(0, len(intervals), 2):
        if i + 1 == len(intervals):
            next_intervals.append(intervals[i])
            continue
        lo, mid, left = intervals[i]
        mid2, hi, right = intervals[i+1]
        assert mid == mid2
        name = f"interval{lo}_{hi}"
        lines.append(f"theorem {name} : Between handled {lo} {hi} := split {left} {right}")
        next_intervals.append((lo, hi, name))
    intervals = next_intervals
_, _, total = intervals[0]
lines.extend(["", "theorem excluded_unrealizable (id : Id) (h : ReducedExcluded.excluded id = true) :",
              "    ¬ Realizable (packed (sites id) (codes id)) := by",
              f"  have proof := {total} id.val (Nat.zero_le _) id.isLt",
              "  unfold handled at proof", "  rw [numbered_val] at proof", "  exact proof h",
              "end Erdos132.Coverage.AlgebraicCatalogue",
              "#print axioms Erdos132.Coverage.AlgebraicCatalogue.excluded_unrealizable"])
(out / "AllActualExclusions.lean").write_text("\n".join(lines) + "\n")
print(f"exactly {len(chosen)} algebraic obstruction entries, {len(models)} enumerated IDs")
