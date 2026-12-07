#!/usr/bin/env python3
"""Generate one bounded slice of positive cores with proved word-price adapters.

The source proves each complete core, verifies its exact packed catalogue
lookup in Lean, and assembles the whole requested index interval. It does
not schedule a compiler or generate any other interval.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from nine_positive_words import Generator, ORIGINAL_GENERATOR_SHA256


CERTIFICATE_SHA256 = "8cfeeee9ece3ead3c4d57131fb30313cbef23c13c1f624de5ca9f1b7dc589abf"
CORE_TABLE_SHA256 = "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9"
TABLE_MODULE_SHA256 = "7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c"
WORD_GENERATOR_SHA256 = "d62131cef9dfad75d5ddec5840b635338df2553746611c22a13f1bd9ae01405c"
TOTAL = 14664


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("cores", type=Path)
    parser.add_argument("table_module", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, required=True)
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--numeric-only", action="store_true",
                        help="Calibrate core computation without importing the catalogue lookup table")
    args = parser.parse_args()
    for helper, expected in [("nine_positive_words.py", WORD_GENERATOR_SHA256),
                             ("nine_positive_lean.py", ORIGINAL_GENERATOR_SHA256)]:
        if digest(Path(__file__).with_name(helper)) != expected:
            raise ValueError("Frozen source generator changed: " + helper)
    for path, expected in [(args.certificate, CERTIFICATE_SHA256), (args.cores, CORE_TABLE_SHA256),
                           (args.table_module, TABLE_MODULE_SHA256)]:
        if digest(path) != expected:
            raise ValueError("Frozen input changed: " + str(path))
    if not 1 <= args.count <= 32 or not 0 <= args.start < TOTAL:
        raise ValueError("Use one interval of 1 to 32 cores within the catalogue")
    stop = min(TOTAL, args.start + args.count)
    cores = json.loads(args.cores.read_text())
    if len(cores) != TOTAL or cores != sorted(set(cores)):
        raise ValueError("Invalid ordered catalogue")
    with gzip.open(args.certificate, "rt") as handle:
        all_records = [json.loads(line) for line in handle]
    if [r["core"] for r in all_records] != cores:
        raise ValueError("Positive certificate catalogue differs from coverage catalogue")
    selected = all_records[args.start:stop]
    pivoted = any(node[0] == "P" for record in selected for node in record["colours"])
    rules = "NineMaskWordLeaves"
    lines = ["module", "prelude", "public import W868Draft." + rules]
    if pivoted:
        lines.append("public import W868Draft.NineMaskPivot")
    if not args.numeric_only:
        lines.append("public import W868Draft.NineCatalogueData")
    lines += ["", "@[expose] public section",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 4000000",
             "set_option exponentiation.threshold 1024", ""]
    expected_declarations = []
    for record in selected:
        namespace = "W868.NineMasks.WordCore" + str(record["core"])
        source = Generator(record, namespace).render()
        for line in source.splitlines():
            if line in {"module", "prelude", "@[expose] public section"}:
                continue
            if line.startswith(("public import ", "set_option ")):
                continue
            lines.append(line)
        lines.append("")
        expected_declarations.append(namespace + ".checked")
    name = f"checked_{args.start}_{stop}"
    indexed_lines = ["namespace W868.NineMasks.WordBatches", "", f"theorem {name} (k : Fin {TOTAL})",
              f"    (lower : {args.start} ≤ k.val) (upper : k.val < {stop}) :",
              "    Result (W868.NineCatalogue.table9 k) (28-edgeCount (W868.NineCatalogue.table9 k)) := by"]
    alternatives = " ∨ ".join(f"k.val = {i}" for i in range(args.start, stop))
    indexed_lines.append("  have choices : " + alternatives + " := by omega")
    if stop - args.start > 1:
        indexed_lines.append("  rcases choices with " + " | ".join("h" for _ in selected))
    for index, record in enumerate(selected, args.start):
        pad = "    " if len(selected) > 1 else "  "
        if len(selected) > 1:
            indexed_lines.append("  ·")
        equality = "h" if len(selected) > 1 else "choices"
        indexed_lines += [pad + f"have exactIndex : k = ⟨{index},by decide⟩ := Fin.ext {equality}",
                  pad + "subst k",
                  pad + f"have entry : W868.NineCatalogue.table9 ⟨{index},by decide⟩ = {record['core']} := by decide",
                  pad + "rw [entry]", pad + f"exact W868.NineMasks.WordCore{record['core']}.checked"]
    indexed_lines += ["", "end W868.NineMasks.WordBatches", "", "#print axioms W868.NineMasks.WordBatches." + name]
    if not args.numeric_only:
        lines += indexed_lines
        expected_declarations.append("W868.NineMasks.WordBatches." + name)
    text = "\n".join(lines) + "\n"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(text)
    manifest = {"source": str(args.output), "sha256": digest(args.output), "start": args.start,
                "stop": stop, "cores": cores[args.start:stop], "expected_declarations": expected_declarations,
                "indexed_table_transport": not args.numeric_only,
                "inputs": [{"path": str(p), "sha256": digest(p)}
                           for p in [args.certificate, args.cores, args.table_module]],
                "rules_module": "W868Draft." + rules,
                "generator_sha256": digest(Path(__file__)),
                "core_generator_sha256": digest(Path(__file__).with_name("nine_positive_words.py")),
                "original_helper_sha256": ORIGINAL_GENERATOR_SHA256, "pivot_required": pivoted,
                "native_verification": "Pending; this generator never starts compilation."}
    args.output.with_suffix(".sources.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"path": str(args.output), "sha256": manifest["sha256"], "start": args.start,
                      "stop": stop, "bytes": len(text.encode()), "axiom_reports": len(expected_declarations)}))


if __name__ == "__main__":
    main()
