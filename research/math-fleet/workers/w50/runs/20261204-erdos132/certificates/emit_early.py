"""Generate a full Lean proof for an early rooted level from its archived witness table."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path

import emit_level

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sites", type=int, choices=(5, 6))
parser.add_argument("out", type=Path)
args = parser.parse_args()
n = args.sites
out = args.out
out.mkdir(parents=True, exist_ok=True)
base = Path(__file__).resolve().parent
models = emit_level.load()
parents = [k for k, entry in enumerate(models) if entry[:2] == (n-1, True)]
first, end = parents[0], parents[-1] + 1
if parents != list(range(first, end)):
    raise ValueError("retained parents do not form a single interval")
per = 4**(n-1)
manifest = json.loads((base / "witness-manifest.json").read_text())
row = next(entry for entry in manifest["levels"] if entry["n"] == n)
compressed = (base / f"witnesses-{n}.xz").read_bytes()
raw = lzma.decompress(compressed)
if (hashlib.sha256(compressed).hexdigest() != row["xz_sha256"] or
        hashlib.sha256(raw).hexdigest() != row["sha256"] or
        len(raw) != len(parents) * per * 8 or len(raw) != row["rows"] * 8):
    raise ValueError("the archived rows differ from the manifest or the parent intervals")
(base / f"witnesses-{n}.bin").write_bytes(raw)

root_names = []
for parent in parents:
    name = f"Early{n}Parent{parent}"
    root_names.append(name)
    proof = emit_level.shard(models, n, parent, 0, per, 8)
    proof = proof.replace("public section", "public section\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0")
    (out / (name + ".lean")).write_text(proof)
(out / "roots.txt").write_text("\n".join(root_names) + "\n")

lines = ["module", "public import EarlyCoverage"]
lines.extend("public import " + name for name in root_names)
lines.extend(["public section", "set_option maxRecDepth 8192", "set_option maxHeartbeats 0",
              f"namespace Erdos132.Coverage.Early.Level{n}",
              "open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.Early", "",
              f"@[expose] def indexOK (i : Nat) : Prop := (sites (numbered i) = {n-1} ∧ kept (numbered i) = true) → {first} ≤ i ∧ i < {end}",
              "instance (i : Nat) : Decidable (indexOK i) := by unfold indexOK; infer_instance",
              f"@[expose] def ranges (i : Nat) : Prop := Batch.Range sites codes (eligible {n}) {n-1} (codes (numbered i)) 0 {per}", ""])

def tree(predicate, intervals, prefix):
    """Combine adjacent interval theorems in a balanced binary tree."""
    while len(intervals) > 1:
        merged = []
        for i in range(0, len(intervals), 2):
            if i + 1 == len(intervals):
                merged.append(intervals[i])
                continue
            lo, mid, left = intervals[i]
            mid2, hi, right = intervals[i+1]
            if mid != mid2:
                raise ValueError("gap in an interval certificate")
            name = f"{prefix}_{lo}_{hi}"
            lines.append(f"theorem {name} : Between {predicate} {lo} {hi} := split {left} {right}")
            merged.append((lo, hi, name))
        intervals = merged
    return intervals[0][2]

index_pages = []
for start in range(0, len(models), 64):
    stop = min(start+64, len(models))
    name = f"page{start}"
    lines.append(f"theorem {name} : Between indexOK {start} {stop} := block indexOK {start} {stop-start} (by decide)")
    index_pages.append((start, stop, name))
all_indices = tree("indexOK", index_pages, "indices")

parents_checked = []
for parent in parents:
    name = f"parent{parent}"
    theorem = f"Erdos132.Coverage.ShardN{n}P{parent}R0S{per}.block_{per}_0"
    lines.append(f"theorem {name} : Between ranges {parent} {parent+1} := single (p := ranges) (i := {parent}) {theorem}")
    parents_checked.append((parent, parent+1, name))
all_parents = tree("ranges", parents_checked, "parents")
lines.extend(["", f"theorem all_kept (id : Id) (size : sites id = {n-1}) (keep : kept id = true) :",
              f"    Batch.Range sites codes (eligible {n}) {n-1} (codes id) 0 {per} := by",
              f"  have usable := {all_indices} id.val (Nat.zero_le _) id.isLt",
              "  unfold indexOK at usable", "  rw [numbered_val] at usable",
              "  obtain ⟨lo, hi⟩ := usable ⟨size, keep⟩",
              f"  have result := {all_parents} id.val lo hi",
              "  simpa only [ranges, numbered_val] using result",
              f"end Erdos132.Coverage.Early.Level{n}", "",
              f"#print axioms Erdos132.Coverage.Early.Level{n}.all_kept"])
(out / f"AllEarly{n}.lean").write_text("\n".join(lines) + "\n")
print(f"{len(parents)} parents, {per} rows per parent, {row['rows']} checked witness inputs")
