"""Kernel-check the 653 distance-eight graph rows from the random-access Lean source."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from render_blocks import JOIN


def build(worker, output):
    output.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((worker / "checker/subset-packet.json").read_bytes())
    item, = [item for item in manifest["cases"] if item["role"] == "distance six or greater"]
    raw = (worker / item["source"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != item["sha256"]:
        raise ValueError("source digest changed")
    source = raw.decode()
    direct, = [entry for entry in manifest["cases"] if entry["role"] == "distance 2"]
    common = (worker / direct["source"]).read_bytes()
    if hashlib.sha256(common).hexdigest() != direct["sha256"]:
        raise ValueError("common semantic helper source changed")
    prefix = common.decode().split("namespace Erdos64BoundedCycles.LocalDistance2\n", 1)[0]
    prefix = re.sub(r"^import OMAReductions\.\S+\n", "", prefix, count=1, flags=re.M)
    if "theorem local_search_conclude" not in prefix or "def decodeSubsetRow" not in prefix:
        raise ValueError("missing proof semantics or arithmetic decoder")
    for declaration in ("def decodeSubsetRow ", "def guardedRowValid ", "theorem local_search_conclude "):
        def block(text):
            begin = text.index(declaration)
            return text[begin:text.index("\n\n", begin)]
        if block(prefix) != block(source):
            raise ValueError("far and direct sources disagree at " + declaration)
    imports = re.findall(r"^import (Mathlib\.\S+)$", prefix, re.M)
    imports.append("Mathlib.Data.Nat.Choose.Basic")
    (output / "mathlib-imports.txt").write_text("\n".join(imports) + "\n")
    (output / "SubsetCore.lean").write_text(prefix.rstrip() + "\n\n#print axioms Erdos64BoundedCycles.local_search_conclude\n")

    namespace = "Erdos64BoundedCycles.LocalDistance8"
    start = source.index("namespace " + namespace + "\n")
    stop = source.index("end " + namespace + "\n", start)
    section = source[start:stop]
    data = section[:section.index("private theorem join ")]
    for name in ("db", "witness", "guard", "bases", "rowBlocks", "entry"):
        data = data.replace("private def " + name + " ", "def " + name + " ")
    (output / "SubsetData.lean").write_text("import SubsetCore\n\n" + data
                                           + "end Erdos64BoundedCycles.LocalDistance8\n")

    total, root = map(int, re.search(r"local_search_conclude \(total := (\d+)\) \(root := (\d+)\)", section).groups())
    labels = re.search(r"near db witness (\[[,\d]+\])", section)[1]
    if (total, root) != (653, 652):
        raise ValueError("unexpected distance-eight extent")
    group = 8
    names = []
    for lo in range(0, total, group):
        name = f"SubsetRows{lo:03d}"
        length = min(group, total - lo)
        text = ["import SubsetData", "", "namespace Erdos64BoundedCycles.LocalDistance8", "",
                "set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                f"theorem rows{lo} : ∀ j : Fin {length}, guardedRowValid db guard 21 ({lo}+j.val) = true := by",
                "  decide +kernel", "", f"#print axioms rows{lo}", "", "end Erdos64BoundedCycles.LocalDistance8", ""]
        (output / (name + ".lean")).write_text("\n".join(text))
        names.append(name)
    assembled = [*["import " + name for name in names], "",
                 "namespace Erdos64BoundedCycles.LocalDistance8", "", "open SimpleGraph", "", JOIN, ""]

    def combine(lo, hi):
        if hi == lo + 1:
            return f"rows{lo * group}"
        mid = (lo + hi) // 2
        left_term, right_term = combine(lo, mid), combine(mid, hi)
        first, split, end = lo * group, mid * group, min(total, hi * group)
        name = f"range{first}to{end}"
        assembled.extend([f"private theorem {name} : ∀ j : Fin {end-first}, guardedRowValid db guard 21 ({first}+j.val) = true :=",
                          f"  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := {first})",
                          f"    (left := {split-first}) (right := {end-split}) {left_term} {right_term}", ""])
        return name

    end = combine(0, len(names))
    complete = section[section.index("theorem complete "):].strip()
    if complete.count("allRows") != 1:
        raise ValueError("the source theorem has an unexpected final premise")
    complete = complete.replace("allRows", "every_checked_row")
    assembled.extend([f"theorem every_checked_row (i : Fin {total}) : guardedRowValid db guard 21 i = true := by",
                      f"  simpa using {end} i", "", "set_option maxRecDepth 100000 in",
                      "set_option maxHeartbeats 0 in",
                      f"theorem initial_row_fits : checkedCopy 9 (namedPathEdges 8) (db {root}) {labels} = true := by",
                      "  decide +kernel", "", "set_option maxRecDepth 100000 in",
                      "set_option maxHeartbeats 0 in", complete, "", "#print axioms every_checked_row",
                      "#print axioms initial_row_fits", "#print axioms complete",
                      "", "end Erdos64BoundedCycles.LocalDistance8", ""])
    (output / "SubsetEightAll.lean").write_text("\n".join(assembled))
    relation = (worker / "lean/MaskAdjacency.lean").read_text()
    relation = relation.replace("import NeighborLocal", "import SubsetCore", 1)
    relation = relation.replace("namespace W402", "namespace Erdos64BoundedCycles", 1)
    relation = relation.replace("end W402", "end Erdos64BoundedCycles", 1)
    (output / "SubsetAdjacency.lean").write_text(relation + "\n#print axioms Erdos64BoundedCycles.rowWith_mask\n")
    colex = (worker / "lean/SubsetColex.lean").read_text()
    colex = colex.replace("import SubsetRowFields", "import SubsetCore", 1)
    colex = colex.replace("namespace W402", "namespace Erdos64BoundedCycles", 1)
    colex = colex.replace("end W402", "end Erdos64BoundedCycles", 1)
    (output / "SubsetColexProof.lean").write_text(colex + "\n#print axioms Erdos64BoundedCycles.unrankGraph_eq_subsetAtRank\n")
    (output / "modules.txt").write_text("\n".join(["SubsetCore", "SubsetData", *names, "SubsetEightAll", "SubsetAdjacency", "SubsetColexProof"]) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    build(args.worker.resolve(), args.output.resolve())
