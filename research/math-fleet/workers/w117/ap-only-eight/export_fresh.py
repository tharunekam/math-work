"""Export clauses directly from the exact kernel-checked Lean numerals and compare DIMACS metadata."""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path
from zipfile import ZipFile

archive, comparison, output = map(Path, sys.argv[1:])
assert hashlib.sha256(archive.read_bytes()).hexdigest() == "0039168c102294622a13f999993989e296cc42fee476ad8c4058f6da7ac04baf"
with ZipFile(archive) as z:
    source = z.read("APPlacements.lean")
    receipt = json.loads(z.read("APPlacements.json"))
    assert receipt["exit"] == 0 and receipt["source_sha256"] == hashlib.sha256(source).hexdigest()
    assert hashlib.sha256(z.read("APPlacements.olean")).hexdigest() == receipt["object_sha256"]
text = source.decode()
cells = {name: ast.literal_eval(nums) for name, nums in re.findall(r"^def (cells\d+) : List Nat := (\[[\d,]+\])$", text, re.M)}
order = re.search(r"^def placements : List \(List Nat\) := \[([a-z\d,]+)\]$", text, re.M).group(1).split(",")
existing = [165,169,190,203,204,229,248,261]
expected = json.loads(comparison.read_text())["placements"]
assert len(cells) == len(order) == len(set(order)) == len(expected) == 46
rows = []
for name, item in zip(order, expected):
    xs = cells[name]
    assert len(xs) == len(set(xs)) == 8 and all(0 <= x < 278 for x in xs)
    signed = [-x-1 for x in xs]
    assert signed == item["clause"]
    assert (xs == existing) == item["already_kernel_verified_original_eight"]
    if xs != existing:
        rows.append(signed)
assert len(rows) == len(set(map(tuple, rows))) == 45
output.write_text("p cnf 278 45\n" + "".join(" ".join(map(str, xs)) + " 0\n" for xs in rows))
print(json.dumps({"dimacs_sha256": hashlib.sha256(output.read_bytes()).hexdigest(), "positions_source_sha256": receipt["source_sha256"], "row_count": len(rows)}))
