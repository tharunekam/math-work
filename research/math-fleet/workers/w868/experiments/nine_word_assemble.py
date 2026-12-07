#!/usr/bin/env python3
"""Assemble indexed word batches by a checked binary interval tree.

The generated Lean imports the actual batch theorems. Manifests choose the
module names and intervals but do not establish any theorem. Every final
claim still requires an ordinary strict Lake build and axiom audit.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re


TOTAL = 14664
TABLE_SHA256 = "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9"
WORD_GENERATOR_SHA256 = "d62131cef9dfad75d5ddec5840b635338df2553746611c22a13f1bd9ae01405c"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path, help="The ordinary project W868Draft directory")
    parser.add_argument("manifests", type=Path, nargs="+")
    parser.add_argument("--coverage-module", default="W868Draft.NineCatalogueStage9Coverage")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", args.coverage_module):
        raise ValueError("Invalid explicit coverage module name")
    leaves = []
    for path in args.manifests:
        m = json.loads(path.read_text())
        if m.get("indexed_table_transport") is not True:
            raise ValueError("Every assembled batch must prove its table indices: " + str(path))
        if m.get("rules_module") != "W868Draft.NineMaskWordLeaves":
            raise ValueError("Expected the word-price generator: " + str(path))
        if m.get("core_generator_sha256") != WORD_GENERATOR_SHA256:
            raise ValueError("Word generator fingerprint changed: " + str(path))
        if TABLE_SHA256 not in [entry["sha256"] for entry in m.get("inputs", [])]:
            raise ValueError("Missing frozen sorted-table binding: " + str(path))
        lo, hi = m["start"], m["stop"]
        if not isinstance(lo, int) or not isinstance(hi, int) or not 0 <= lo < hi <= TOTAL:
            raise ValueError("Invalid index interval")
        if len(m["cores"]) != hi - lo:
            raise ValueError("Incomplete local core inventory")
        declaration = f"W868.NineMasks.WordBatches.checked_{lo}_{hi}"
        if declaration not in m["expected_declarations"]:
            raise ValueError("Missing exact range theorem in manifest")
        recorded = Path(m["source"])
        candidate = path.parent / recorded.name
        if not candidate.exists():
            candidate = recorded
        if digest(candidate) != m["sha256"]:
            raise ValueError("Batch source hash differs from manifest: " + str(candidate))
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", candidate.stem):
            raise ValueError("Invalid module basename")
        leaves.append({"lo": lo, "hi": hi, "module": "W868Draft." + candidate.stem,
                       "theorem": declaration, "source": str(candidate),
                       "sha256": m["sha256"], "manifest_sha256": digest(path)})
    leaves.sort(key=lambda entry: entry["lo"])
    boundary = 0
    for entry in leaves:
        if entry["lo"] != boundary:
            raise ValueError("Batch coverage has a gap or overlap at " + str(boundary))
        boundary = entry["hi"]
    if boundary != TOTAL:
        raise ValueError("Batch coverage does not reach all 14664 entries")
    args.output.mkdir(parents=True, exist_ok=True)
    generated = []

    def write(name, text, declarations):
        output = args.output / (name + ".lean")
        output.write_text(text)
        generated.append({"module": "W868Draft." + name, "source": str(output),
                          "sha256": digest(output), "expected_declarations": declarations})
        return "W868Draft." + name

    def combine(nodes):
        if len(nodes) == 1:
            return nodes[0]
        midpoint = len(nodes) // 2
        left, right = combine(nodes[:midpoint]), combine(nodes[midpoint:])
        if left["hi"] != right["lo"]:
            raise ValueError("Nonadjacent binary children")
        lo, split, hi = left["lo"], left["hi"], right["hi"]
        declaration = f"W868.NineMasks.WordRanges.checked_{lo}_{hi}"
        name = f"NineWordRange{lo}To{hi}"
        text = (
            "module\nprelude\n"
            f"public import {left['module']}\npublic import {right['module']}\n\n"
            "@[expose] public section\nnamespace W868.NineMasks.WordRanges\n\n"
            f"theorem checked_{lo}_{hi} (k : Fin {TOTAL})\n"
            f"    (lower : {lo} ≤ k.val) (upper : k.val < {hi}) :\n"
            "    W868.NineMasks.Result (W868.NineCatalogue.table9 k)\n"
            "      (28-W868.NineMasks.edgeCount (W868.NineCatalogue.table9 k)) := by\n"
            f"  by_cases side : k.val < {split}\n"
            f"  · exact {left['theorem']} k lower side\n"
            f"  · exact {right['theorem']} k (by omega) upper\n\n"
            "end W868.NineMasks.WordRanges\n\n"
            f"#print axioms {declaration}\n"
        )
        module = write(name, text, [declaration])
        return {"lo": lo, "hi": hi, "module": module, "theorem": declaration}

    root = combine(leaves)
    numeric = (
        "module\nprelude\n"
        f"public import {root['module']}\n\n"
        "@[expose] public section\nnamespace W868.NineMasks\n\n"
        f"theorem all_cores (k : Fin {TOTAL}) :\n"
        "    Result (W868.NineCatalogue.table9 k) (28-edgeCount (W868.NineCatalogue.table9 k)) :=\n"
        f"  {root['theorem']} k (Nat.zero_le _) k.isLt\n\n"
        "end W868.NineMasks\n\n#print axioms W868.NineMasks.all_cores\n"
    )
    write("NinePositiveVerified", numeric, ["W868.NineMasks.all_cores"])
    final = (
        "import W868Draft.ExactTwentyNine\nimport W868Draft.NineMaskGraph\n"
        "import W868Draft.NinePositiveVerified\n"
        f"import {args.coverage_module}\n\n"
        "namespace W868.SmallestNonfold\n\n"
        "theorem positive_nine : W868.NineCover.PositiveNine :=\n"
        "  W868.NineMasks.positive_nine_of_catalogue W868.NineCatalogue.table9\n"
        "    W868.NineCatalogue.Stage9Coverage.coverage W868.NineMasks.all_cores\n\n"
        "theorem minima :\n"
        "    IsLeast {m : Nat | ObstructionSize m} 29 ∧\n"
        "      IsLeast {n : Nat | ObstructionOrder n} 29 :=\n"
        "  minima_of_positive_nine positive_nine\n\n"
        "end W868.SmallestNonfold\n\n"
        "#print axioms W868.SmallestNonfold.positive_nine\n"
        "#print axioms W868.SmallestNonfold.minima\n"
    )
    write("ExactTwentyNineVerified", final,
          ["W868.SmallestNonfold.positive_nine", "W868.SmallestNonfold.minima"])
    report = {"status": "PREPARED_REQUIRES_STRICT_KERNEL_BUILDS", "total": TOTAL,
              "table_sha256": TABLE_SHA256, "leaves": leaves, "generated": generated,
              "coverage_module": args.coverage_module,
              "coverage_theorem": "W868.NineCatalogue.Stage9Coverage.coverage",
              "final_numeric_module": "W868Draft.NinePositiveVerified",
              "final_graph_module": "W868Draft.ExactTwentyNineVerified",
              "generator_sha256": digest(Path(__file__))}
    (args.output / "nine-word-assembly.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"batches": len(leaves), "generated_modules": len(generated),
                      "numeric_module": report["final_numeric_module"],
                      "final_module": report["final_graph_module"]}))


if __name__ == "__main__":
    main()
