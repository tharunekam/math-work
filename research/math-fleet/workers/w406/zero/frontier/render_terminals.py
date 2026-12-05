"""Discharge every original zero root satisfying W114's terminal product inequality."""
import argparse
from collections import Counter
import hashlib
import json
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "positive"))
from audit_graph import ZERO, ZERO_BLOB, records
from render_positive_forest import WIDTH, cut_parameters


def render(rows, output):
    output.mkdir(parents=True, exist_ok=True)
    namespace = "MathFleet.W406.Forest47"
    directory = output / "MathFleet/W406/Forest47"
    directory.mkdir(parents=True, exist_ok=True)
    modules = {}
    modules["Cuts"] = cut_parameters(rows)
    groups = []
    counts = Counter()
    for start in range(0, len(rows), WIDTH):
        name = f"{start // WIDTH:03d}"
        group = rows[start:start + WIDTH]
        members, constructors = [], []
        for index, row in enumerate(group, start):
            s = row["state"]
            xs = list(map(int, s["X"]))
            if s["level"] <= 0 or s["c"] != 0 or len(xs) != len(set(xs)):
                raise ValueError(f"unexpected zero state at {index}")
            field = f"z{index:04d}"
            if 6 * prod(xs) <= int(s["D"]):
                if row["rows"] != 1:
                    raise ValueError(f"terminal node with descendants at {index}")
                constructors.append(f"  {field} := .base (by decide)")
                counts["terminal"] += 1
            else:
                factors = "[" + ",".join(map(str, xs)) + "]"
                members.append(f"  {field} : ZeroThree.Valid {s['level']} {s['b']} {s['D']} {factors}")
                constructors.append(f"  {field} := h.{field}")
                counts["remaining"] += 1
        if not members:
            raise ValueError("all-terminal groups require a nullary parameter")
        groups.append(name)
        modules["Terminals" + name] = "\n".join([
            f"import {namespace}.Cuts", "", f"namespace {namespace}", "open MathFleet.W114",
            f"structure Remaining{name} : Prop where", *members, "",
            f"theorem fill{name} (h : Remaining{name}) : CutGroup{name} where",
            *constructors, "", f"#print axioms fill{name}", f"end {namespace}", ""])
    modules["TerminalFrontier"] = "\n".join([
        *[f"import {namespace}.Terminals{name}" for name in groups], "", f"namespace {namespace}",
        "structure NonterminalCuts : Prop where",
        *[f"  g{name} : Remaining{name}" for name in groups], "",
        "theorem supplyTerminalCuts (h : NonterminalCuts) : CutProofs where",
        *[f"  g{name} := fill{name} h.g{name}" for name in groups], "",
        "#print axioms supplyTerminalCuts", f"end {namespace}", ""])
    manifest = {}
    for name, content in modules.items():
        path = directory / (name + ".lean")
        path.write_text(content)
        manifest[str(path.relative_to(output))] = hashlib.sha256(content.encode()).hexdigest()
    if dict(counts) != {"remaining": 3837, "terminal": 1121} or len(groups) != 155:
        raise ValueError(f"unexpected original frontier: {counts}")
    return {"original_zero_blob": ZERO_BLOB, "zero_roots": len(rows), **counts, "groups": len(groups),
            "source_sha256": manifest}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(render(records(args.evidence, ZERO, ZERO_BLOB), args.output), indent=2))
