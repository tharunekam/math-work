"""Verify the two-sided crossing certificate with ordinary Lean 4.33.1."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from census22_slices import read_inputs
from native_project import configure

OPTIONS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]
NS = "Erdos142Interval90.Boundary"
DATA = NS + ".Exact22"
build, prior, executable = (Path(p).resolve() for p in sys.argv[1:4])
mode = sys.argv[4]
assert mode in ("pilot", "full")
stock, compiler, restore = configure(build, prior, executable)
if mode == "full":
    previous = json.loads((build / "boundary-receipt.json").read_bytes())
    assert previous["source"] == os.environ["GITHUB_SHA"] and previous["run"] == os.environ["GITHUB_RUN_ID"]
    assert previous["compiler"] == compiler and previous["mode"] == "pilot" and previous["exit_status"] == 0
for module in ("TruthColumns", "TruthSelections"):
    shutil.copyfile(HERE.parent / "lean" / (module + ".lean"), build / (module + ".lean"))
for module in ("BoundarySites", "BoundaryGeometry", "BoundaryComposition"):
    shutil.copyfile(HERE / (module + ".lean"), build / (module + ".lean"))
restore("BoundaryComposition")

def kernel(name, imports, lines):
    source = build / (name + ".lean")
    header = ["import " + item for item in imports] + ["", "namespace " + DATA, "open " + NS, *OPTIONS, ""]
    contents = "\n".join(header + lines + ["end " + DATA]) + "\n"
    if mode == "full" and source.is_file() and (build / (name + ".olean")).is_file():
        if source.read_text(encoding="utf-8") == contents:
            return
    source.write_text(contents, encoding="utf-8", newline="\n")
    stock.kernel(build, name)

def tree(values, split):
    if len(values) == 1:
        return values[0]
    mid = len(values)//2
    return split(tree(values[:mid], split), tree(values[mid:], split), mid)

def list_literal(words):
    return "[" + ", ".join(str(w) for w in words) + "]"

def join_lists(parts):
    return tree(parts, lambda a,b,_: f"({a} ++ {b})")


def checked_join(proofs):
    if not proofs:
        return "rfl"
    return tree(proofs, lambda left,right,_: f"(checked_append {left} {right})")

original, buckets, _ = read_inputs()
values = [w for group in buckets for w in group]
exceptions = list(map(int, (HERE / "exception22.txt").read_text().splitlines()))
assert len(exceptions) == 348 and exceptions == sorted(set(exceptions))
size = 2**22
seed = bytearray(size//8)
for word in values:
    point = word % size
    seed[point//8] |= 1 << (point%8)
table = int.from_bytes(seed, "little")
assert table.bit_count() == 32362
for j in range(22):
    stride = 2**j
    if stride < 8:
        zeros = bytes([{1:85, 2:51, 4:15}[stride]]) * (size//8)
    else:
        block = bytes([255])*(stride//8) + bytes(stride//8)
        zeros = block*(size//(2*stride))
    table |= (table & int.from_bytes(zeros, "little")) << stride
assert table.bit_length() <= size and table.bit_count() == 1703072
binary = table.to_bytes(size//8, "little")
page_bits = 4096
leaves = []
for byte in range(0, len(binary), page_bits//8):
    value = int.from_bytes(binary[byte:byte+page_bits//8], "little")
    leaves.append(f"(.word {hex(value)})")
banks = []
for first in range(0, len(leaves), 32):
    bank = first//32
    name = f"BoundaryPages{bank:02}"
    term = tree(leaves[first:first+32], lambda a,b,n: f"(.split {n*page_bits} {a} {b})")
    kernel(name, ["BoundaryComposition"], [f"def bank{bank:02} : Pages := {term}"])
    banks.append(name)
at = tree([f"bank{i:02}" for i in range(len(banks))],
          lambda a,b,n: f"(.split {n*32*page_bits} {a} {b})")
kernel("BoundaryData", banks, ["def pages : Pages := " + at, "def exceptions : List Nat := " + list_literal(exceptions),
    "theorem checked_append {α : Type} {a b : List α} {f : α → Bool}",
    "    (left : a.all f = true) (right : b.all f = true) : (a ++ b).all f = true := by",
    "  simp only [List.all_append, left, right, Bool.true_and]"])

def close_bit(j):
    name = f"BoundaryClosed{j:02}"
    kernel(name, ["BoundaryData"], [f"theorem closed{j:02} :",
        f"    shifted pages.packed 22 {j} &&& pages.packed = shifted pages.packed 22 {j} := by decide +kernel"])
    return name

with ThreadPoolExecutor(max_workers=2) as pool:
    closures = list(pool.map(close_bit, range(22)))
cases = [f"  | {j} => exact closed{j:02}" for j in range(22)]
kernel("BoundaryClosed", closures, ["theorem closed : Closed pages.packed 22 := by",
    "  intro j inside", "  match j with", *cases, "  | j+22 => omega"])
# Prove the small exceptional matrix in separately evaluable rows. Shared literal
# masks are checked by the kernel in the exact arithmetic expression 'collides'.
rows = []
for i in range(0, len(exceptions), 12):
    name = f"BoundaryMatrix{i//12:02}"
    term = list_literal(exceptions[i:i+12])
    kernel(name, ["BoundaryData"], [f"def ex{i:03} : List Nat := {term}",
        f"theorem matrix{i:03} : ex{i:03}.all (fun a => exceptions.all (collides a)) = true := by decide +kernel"])
    rows.append((i,name))
assembled = join_lists([f"ex{i:03}" for i,_ in rows])
kernel("BoundaryMatrix", [n for _,n in rows], [
    "theorem matrix : exceptions.all (fun a => exceptions.all (collides a)) = true := by",
    f"  change ({assembled}).all _ = true",
    "  exact " + checked_join([f"matrix{i:03}" for i,_ in rows])])
exports = [("BoundaryGeometry", NS+"."+k) for k in ("mask_increment","increase","monotone","bans_clear","reaches_allowed")]
exports += [("BoundaryComposition", NS+".exclude"), ("BoundaryClosed", DATA+".closed"), ("BoundaryMatrix", DATA+".matrix")]
keys = [3, 294, 341] if mode == "pilot" else list(range(1024))
names = []
for key in keys:
    name = f"BoundaryKey{key:04}"
    words = buckets[key]
    lines = []
    pieces = []
    for i in range(0, len(words), 64):
        label = f"w{key:04}_{i//64:03}"
        lines += [f"def {label} : List Nat := " + list_literal(words[i:i+64]),
                  f"theorem {label}_ok : {label}.all (approved pages exceptions) = true := by decide +kernel"]
        pieces.append(label)
    label = f"key{key:04}"
    lines += [f"def {label} : List Nat := " + (join_lists(pieces) if pieces else "[]"),
              f"theorem {label}_ok : {label}.all (approved pages exceptions) = true := by"]
    lines.append("  exact " + checked_join([p+"_ok" for p in pieces]))
    kernel(name, ["BoundaryData"], lines)
    names.append(name)

for i in range(0, len(keys), 32):
    name = f"BoundaryVerified{i//32:02}"
    group = keys[i:i+32]
    labels = [f"key{k:04}" for k in group]
    lines = [f"def section{i//32:02} : List Nat := " + join_lists(labels),
             f"theorem section{i//32:02}_ok : section{i//32:02}.all (approved pages exceptions) = true := by",
             "  exact " + checked_join([p+"_ok" for p in labels])]
    kernel(name, names[i:i+32], lines)

groups = [f"section{i//32:02}" for i in range(0,len(keys),32)]
modules = [f"BoundaryVerified{i:02}" for i in range(len(groups))]
root = "BoundaryPilot" if mode == "pilot" else "BoundaryAll22"
kernel(root, ["BoundaryClosed", "BoundaryMatrix", *modules], [
    "open FourTermInterval FourTermInterval.Extrema",
    "def words : List Nat := " + join_lists(groups),
    "theorem checked : words.all (approved pages exceptions) = true := by",
    "  exact " + checked_join([p+"_ok" for p in groups]),
    "theorem no_matching_ends {s : Nat → Bool} (free : Free s 90)",
    "    (left : mask s 0 45 ∈ words) (right : mask (reversed s) 0 45 ∈ words) : False :=",
    "  exclude closed free (List.all_eq_true.mp checked _ left) (List.all_eq_true.mp checked _ right) matrix"])
exports += [(root, DATA+".no_matching_ends")]
record = {"source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "compiler": compiler, "mode": mode, "width": 45, "population": 22,
          "covered_first_digits": keys, "profiles": sum(len(buckets[k]) for k in keys),
          "table_sha256": sha256(binary).hexdigest(), "closure_checks": 22, "exceptional_masks": 348,
          "matrix_pairs": len(exceptions)**2, "catalogue_sha256": original["catalogue_sha256"],
          "axioms": stock.audit(build, "AuditBoundary", exports), "exit_status": 0}
(build/"boundary-receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record), flush=True)
