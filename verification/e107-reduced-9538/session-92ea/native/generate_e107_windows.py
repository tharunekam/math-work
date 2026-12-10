#!/usr/bin/env python3
"""Generate smaller decision leaves for the four unchanged E107 hypotheses.

This changes only finite index partitioning. It does not change the imported
predicate, data, decision decoder, row selector, or canonical reduction.
Run this script in the persistent terminal; no Lean command is invoked.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1"
CANONICAL_MODULE = "OMAReductions.R_" + TARGET.replace(".", "_")
CANONICAL_NAMESPACE = "OMA.R_" + TARGET.replace(".", "_")
RANGES = ((0, 256), (256, 512), (512, 768), (768, 990))
LEAF_SIZES = (1, 2, 4, 8)
MAX_FILE_BYTES = 512 * 1024
ORIGINAL_SHA256 = "26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb"
LINT_COMMIT = "c6e778012e2186c25834ce22e746123c19c5e7f2"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def name(lo: int, hi: int) -> str:
    return f"e107Window_{lo}_{hi}"


def range_body(lo: int, hi: int, leaf_size: int):
    """Postorder balanced joins of consecutive nonempty leaves."""
    leaves = [(start, min(start + leaf_size, hi)) for start in range(lo, hi, leaf_size)]
    blocks = []
    joins = []

    def visit(items):
        if len(items) == 1:
            start, stop = items[0]
            blocks.append(
                "set_option maxHeartbeats 0 in\n"
                "set_option maxRecDepth 131072 in\n"
                f"private theorem {name(start, stop)} : "
                f"E107Window e107DispatchCase {start} {stop-start} := by decide +kernel"
            )
            return start, stop, 0
        mid = len(items) // 2
        left, right = visit(items[:mid]), visit(items[mid:])
        start, cut, depth_left = left
        next_start, stop, depth_right = right
        assert cut == next_start and start < cut < stop
        blocks.append(
            f"private theorem {name(start, stop)} : "
            f"E107Window e107DispatchCase {start} {stop-start} :=\n"
            f"  e107WindowJoin (s := {start}) (n := {cut-start}) (m := {stop-cut}) "
            f"{name(start, cut)} {name(cut, stop)}"
        )
        joins.append({"range": [start, stop], "left": [start, cut], "right": [cut, stop]})
        return start, stop, 1 + max(depth_left, depth_right)

    first, last, depth = visit(leaves)
    assert (first, last) == (lo, hi)
    assert len(joins) == len(leaves) - 1
    assert len({name(a, b) for a, b in leaves} |
               {name(*node["range"]) for node in joins}) == len(blocks)
    assert [i for a, b in leaves for i in range(a, b)] == list(range(lo, hi))
    return "\n\n".join(blocks), leaves, joins, depth


def generate(mode: str, leaf_size: int, module: str | None = None):
    assert mode in ("native", "canonical") and leaf_size in LEAF_SIZES
    module = module or ("ExactCore" if mode == "native" else CANONICAL_MODULE)
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", module) is None:
        raise ValueError("Module must be an ordinary Lean module identifier")
    files = {}
    rows = []
    for index, (lo, hi) in enumerate(RANGES, 1):
        body, leaves, joins, depth = range_body(lo, hi, leaf_size)
        if mode == "native":
            filename = f"ExactRange{index}.lean"
            header = (f"import {module}\n\nopen E107ExactAccess\n\n"
                      "namespace OMA.E107CompactProof\n\n")
            footer = (
                f"\n\ntheorem exactRange{index} : E107Window e107DispatchCase {lo} {hi-lo} :=\n"
                f"  {name(lo, hi)}\n\n"
                f"#print axioms exactRange{index}\n\n"
                "end OMA.E107CompactProof\n"
            )
            theorem = f"OMA.E107CompactProof.exactRange{index}"
            statement = f"E107Window e107DispatchCase {lo} {hi-lo}"
        else:
            filename = f"proofs/{TARGET}.H{index}.lean"
            header = (
                f"import {module}\n\nnamespace OMA.E107CompactProof\n\n"
                "open private E107Window e107DispatchCase e107WindowJoin "
                f"from {module}\n\n"
            )
            footer = (
                "\n\nend OMA.E107CompactProof\n\n"
                f"theorem OMA.solution : {CANONICAL_NAMESPACE}.H{index} :=\n"
                f"  OMA.E107CompactProof.{name(lo, hi)}\n"
            )
            theorem = "OMA.solution"
            statement = f"{CANONICAL_NAMESPACE}.H{index}"
        content = (header + body + footer).encode()
        if len(content) > MAX_FILE_BYTES:
            raise ValueError(f"{filename} exceeds 512 KiB")
        files[filename] = content
        rows.append({
            "file": filename, "bytes": len(content), "sha256": sha(content),
            "theorem": theorem, "statement": statement,
            "original_window": {"start": lo, "length": hi-lo},
            "half_open_range": [lo, hi], "leaf_intervals": leaves,
            "leaf_count": len(leaves), "join_count": len(joins), "join_depth": depth,
            "joins": joins,
        })
    coverage = [i for row in rows for a, b in row["leaf_intervals"] for i in range(a, b)]
    assert coverage == list(range(990)) and len(set(coverage)) == 990
    manifest = {
        "scope": "Index-only partition experiment; no numerical success or canonical acceptance asserted.",
        "mode": mode, "leaf_size_maximum": leaf_size, "import_module": module,
        "canonical_target": TARGET, "original_source_sha256": ORIGINAL_SHA256,
        "fixed_hypotheses": [{"name": f"H{i}", "start": lo, "length": hi-lo}
                             for i, (lo, hi) in enumerate(RANGES, 1)],
        "coverage": {"first": 0, "exclusive_end": 990, "count": 990,
                     "contiguous": True, "duplicates": 0},
        "unchanged_imported_predicate": "E107Window e107DispatchCase",
        "native_interface": "E107ExactAccess transparent aliases from the checked core",
        "canonical_interface": "Short open private names inside OMA.E107CompactProof",
        "source_options": {"maxHeartbeats": 0, "maxRecDepth": 131072},
        "async_option": "Elab.async=false belongs on the compiler CLI, never in canonical source.",
        "canonical_axiom_audit": "Use the stock guard; canonical source has no #print command.",
        "lint_reference": {"repository": "lefttosolve2/open-math-agents",
                           "commit": LINT_COMMIT, "path": "tools/lint.py"},
        "numerical_verification": "not_run", "canonical_acceptance": False,
        "files": rows,
    }
    return files, manifest


def write_new(path: Path, data: bytes):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != data:
            raise FileExistsError(f"Refusing to overwrite different content: {path}")
        return
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("xb") as output:
        output.write(data)
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("native", "canonical"), required=True)
    parser.add_argument("--leaf-size", type=int, choices=LEAF_SIZES, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--module", help="Imported module; defaults to the current mode's module")
    parser.add_argument("--dependency-source", type=Path,
                        help="Optional: record SHA256/bytes of the imported source without editing it")
    args = parser.parse_args()
    files, manifest = generate(args.mode, args.leaf_size, args.module)
    manifest["generator_sha256"] = sha(Path(__file__).read_bytes())
    if args.dependency_source:
        dependency = args.dependency_source.read_bytes()
        manifest["dependency_source"] = {
            "path": str(args.dependency_source.resolve()),
            "bytes": len(dependency), "sha256": sha(dependency)}
    destination = args.output_dir.resolve()
    for filename, content in files.items():
        write_new(destination / filename, content)
    report = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    if len(report) > MAX_FILE_BYTES:
        raise ValueError("Partition manifest exceeds 512 KiB")
    write_new(destination / "partition-manifest.json", report)
    print(json.dumps({"mode": args.mode, "leaf_size": args.leaf_size,
                      "files": [{"file": row["file"], "bytes": row["bytes"],
                                 "sha256": row["sha256"], "leaves": row["leaf_count"],
                                 "joins": row["join_count"]} for row in manifest["files"]],
                      "coverage_count": 990, "numerical_verification": "not_run"},
                     indent=2))


if __name__ == "__main__":
    main()
