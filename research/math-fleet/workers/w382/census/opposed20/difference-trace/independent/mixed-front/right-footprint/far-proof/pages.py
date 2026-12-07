"""Expand physical far certificates into Lean modules with bounded per-module work."""
import base64
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
NS = "Erdos142Interval90.RightFootprint"


def inputs():
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    partitions = manifest["partitions"]
    assert all(sum(p) == 23 and all(1 <= n <= 20 for n in p) for p in partitions)
    for goal in manifest["goals"]:
        need = goal["need"]
        raw = base64.b64decode((HERE.parent / f"cores-{need}.b64").read_text().strip(), validate=True)
        cores = []
        i = 0
        while i < len(raw):
            c = int.from_bytes(raw[i:i+3], "little")
            cores.append(c)
            i += 3 * (1 + c.bit_count())
        assert i == len(raw) and len(cores) == goal["cores"]
        pieces = []
        for part in goal["pages"]:
            data = base64.b64decode((HERE / part["file"]).read_text().strip(), validate=True)
            assert len(data) == part["bytes"] and sha256(data).hexdigest() == part["sha256"]
            pieces.append(data)
        binary = b"".join(pieces)
        assert sha256(binary).hexdigest() == goal["sha256"]
        cursor = 0

        def tree():
            nonlocal cursor
            tag = binary[cursor]
            cursor += 1
            if tag < 23:
                return f"(.split {67+tag} {tree()} {tree()})"
            widths = partitions[tag-23]
            return "(.leaf [" + ",".join(map(str,widths)) + "])"

        for c in cores:
            before = cursor
            term = tree()
            yield c, need, term, cursor-before
        assert cursor == len(binary)


def generate(build, max_nodes=1024):
    pages, group, claims = [], [], []
    workload = 0

    def flush():
        if not group:
            return
        index = len(pages)
        mod = f"CoreFarPage{index:04}"
        pages.append(mod)
        need = group[0][1]
        name = f"corePage{index:04}"
        lines = ["import CoreFar", "", "namespace " + NS, "open Erdos142Interval90.PhysicalDecision",
                 "set_option maxHeartbeats 0", "set_option maxRecDepth 131072",
                 "private def rows : List (Nat × Certificate) := [",
                 ",\n".join(f"({c}, {term})" for c,_,term in group) + "]",
                 f"def {name} := rows.map (fun r => (r.1,{need}))",
                 f"theorem {name}_bounds : CoreBank {name} := bank_of_all (rows := rows) (need := {need}) (by decide +kernel)",
                 "end " + NS, ""]
        (build / (mod+".lean")).write_text("\n".join(lines), encoding="utf8", newline="\n")
        claims.append((name, name+"_bounds"))

    for c, need, term, size in inputs():
        if group and (need != group[0][1] or workload+size > max_nodes):
            flush()
            group, workload = [], 0
        group.append((c,need,term))
        workload += size
    flush()
    while len(claims) > 1:
        merged = []
        for i in range(0,len(claims),2):
            if i+1 == len(claims):
                merged.append(claims[i])
            else:
                a,x = claims[i]
                b,y = claims[i+1]
                merged.append((f"({a}++{b})",f"(append_banks {x} {y})"))
        claims = merged
    table, proof = claims[0]
    end = [*("import "+p for p in pages),"","namespace "+NS,
           f"def physicalCoreBank : List (Nat × Nat) := {table}",
           f"theorem all_physical_core_bounds : CoreBank physicalCoreBank := {proof}",
           "#print axioms all_physical_core_bounds","end "+NS,""]
    (build / "CoreFarResults.lean").write_text("\n".join(end),encoding="utf8",newline="\n")
    return pages+["CoreFarResults"]
