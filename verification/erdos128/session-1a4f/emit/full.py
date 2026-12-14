#!/usr/bin/env python3
"""Emit a complete compositional Compact14 tree as bounded subtree shards.

No closed numerical check is replaced by an external assertion. Every emitted
leaf requires ordinary kernel reduction; split proofs compose both children.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from compact14 import (HERE, REPO, NS, SESSION, base_rows, integer_rows,
                       encode_leaf, emit_common, leaf_declarations, source_entry,
                       vec, write_json)


def header(imports, namespace):
    return ("\n".join("import " + n for n in imports) + "\n\n"
            "set_option autoImplicit false\nset_option maxRecDepth 32768\n"
            "set_option maxHeartbeats 100000000\n\nnamespace " + namespace +
            "\nopen E128Session1a4f.Compact\n\n")


def full(args):
    raw = args.packet.read_bytes()
    packet = json.loads(raw)
    assert packet["alpha"] == "2/5" and packet["orientation"] == [[8, 9], [8, 11], [8, 12]]
    source_sha = hashlib.sha256(raw).hexdigest()
    assert source_sha == args.expected_sha256
    output = REPO / "lemmas/E128Session1a4f/Numeric"
    output.mkdir(parents=True, exist_ok=True)
    common = emit_common(output)
    frozen = HERE / "full"
    frozen.mkdir(exist_ok=True)
    encoded_path = frozen / "integer-leaves.jsonl.gz"
    modules = [source_entry(common)]
    counts = {}
    stats = dict(leaves=0, splits=0, products=0, halves=0, max_depth=0,
                 max_denominator_digits=0, max_row_scale=1)

    def count(node):
        if node[0] == "r":
            assert len(node) == 2
            n = 1
        else:
            assert node[0] == "b" and len(node) == 5
            n = count(node[3]) + count(node[4])
        counts[id(node)] = n
        return n

    count(packet["tree"])
    cuts = []

    def divide(node, path, context):
        if counts[id(node)] <= args.max_leaves:
            cuts.append((node, path, context))
            return
        assert node[0] == "b"
        a, b = node[1], F(node[2])
        divide(node[3], path + "0", context + [(a, b, 0)])
        divide(node[4], path + "1", context + [(a, b, 1)])

    divide(packet["tree"], "", [])
    cut_names = {path: f"Shard{i:03d}" for i, (_, path, _) in enumerate(cuts)}
    map_entries = []
    base = base_rows()

    def context_system(context):
        expression = "baseSystem"
        for a, b, bit in context:
            row = integer_rows([(a, b)])[0]
            normal, beta = vec(row["row"]), str(row["beta"])
            if bit:
                normal, beta = f"(fun i => -({normal}) i)", f"(-({beta}))"
            expression = f"({expression}).append ({normal}) ({beta})"
        return expression

    def signed_context(context):
        return [(a if bit == 0 else [-x for x in a], b if bit == 0 else -b)
                for a, b, bit in context]

    # mtime=0 gives reproducible compressed bytes.
    with encoded_path.open("wb") as ef:
      with gzip.GzipFile(fileobj=ef, mode="wb", mtime=0) as encoded:
        for shard_index, (root, root_path, context) in enumerate(cuts):
            name = cut_names[root_path]
            namespace = NS + "." + name
            lines = [header([NS + ".Common"], namespace),
                     f"-- Source packet SHA256 {source_sha}; exact subtree path {root_path or '<root>'}.\n",
                     f"def rootSystem : LinearSystem {22 + len(context)} := {context_system(context)}\n"]
            counter = 0

            def visit(node, path, rows, system):
                nonlocal counter
                n = counter
                counter += 1
                r = len(rows)
                tree = f"tree{n}"
                checked = f"checked{n}"
                stats["max_depth"] = max(stats["max_depth"], len(path))
                if node[0] == "r":
                    encoded_rows = integer_rows(rows)
                    data = encode_leaf(node[1], encoded_rows)
                    prefix = f"leaf{n}_"
                    lines.append(leaf_declarations(data, r, prefix))
                    lines.append(f"def {tree} : ProofTree {r} := .leaf {prefix}data")
                    lines.append(f"theorem {checked} : CheckTree {system} graph {tree} := by decide +kernel")
                    record = dict(path=path, integer_rows=encoded_rows, integer_leaf=data)
                    encoded.write((json.dumps(record, separators=(",", ":")) + "\n").encode())
                    map_entries.append(dict(path=path, module=namespace, leaf=namespace + "." + prefix + "data",
                                            checked=namespace + "." + checked, system=namespace + "." + system,
                                            rows=r, products=len(data["products"]), halves=len(data["halves"])))
                    stats["leaves"] += 1
                    stats["products"] += len(data["products"])
                    stats["halves"] += len(data["halves"])
                    stats["max_denominator_digits"] = max(stats["max_denominator_digits"], len(str(data["den"])))
                    stats["max_row_scale"] = max(stats["max_row_scale"], *(x["scale"] for x in encoded_rows))
                    return tree, checked
                assert node[0] == "b"
                a, b = node[1], F(node[2])
                scaled = integer_rows([(a, b)])[0]
                normal, beta = f"normal{n}", f"beta{n}"
                ge_system, le_system = f"geSystem{n}", f"leSystem{n}"
                lines.extend([f"def {normal} : IVec := {vec(scaled['row'])}",
                              f"def {beta} : ℤ := {scaled['beta']}",
                              f"def {ge_system} : LinearSystem {r + 1} := {system}.append {normal} {beta}",
                              f"def {le_system} : LinearSystem {r + 1} := {system}.append (fun i => -{normal} i) (-{beta})"])
                ge_tree, ge_checked = visit(node[3], path + "0", rows + [(a, b)], ge_system)
                le_tree, le_checked = visit(node[4], path + "1", rows + [([-x for x in a], -b)], le_system)
                lines.append(f"def {tree} : ProofTree {r} := .split {normal} {beta} {ge_tree} {le_tree}")
                lines.append(f"theorem {checked} : CheckTree {system} graph {tree} := ⟨{ge_checked}, {le_checked}⟩")
                stats["splits"] += 1
                return tree, checked

            tree, checked = visit(root, root_path, base + signed_context(context), "rootSystem")
            lines.append(f"def tree : ProofTree {22 + len(context)} := {tree}")
            lines.append(f"theorem checked : CheckTree rootSystem graph tree := {checked}")
            lines.append("\nend " + namespace + "\n")
            path = output / (name + ".lean")
            path.write_text("\n\n".join(lines))
            modules.append(source_entry(path))

    # The top assembly is small. It imports each finished subtree and joins
    # complementary branches; every node retains its exact signed system.
    namespace = NS + ".Full"
    lines = [header([NS + "." + n for n in cut_names.values()], namespace)]
    counter = 0

    def assemble(node, path, system, depth):
        nonlocal counter
        n = counter
        counter += 1
        if path in cut_names:
            name = cut_names[path]
            return name + ".tree", name + ".checked"
        assert node[0] == "b"
        row = integer_rows([(node[1], F(node[2]))])[0]
        normal, beta = f"normal{n}", f"beta{n}"
        ge_system, le_system = f"geSystem{n}", f"leSystem{n}"
        lines.extend([f"def {normal} : IVec := {vec(row['row'])}",
                      f"def {beta} : ℤ := {row['beta']}",
                      f"def {ge_system} : LinearSystem {23 + depth} := {system}.append {normal} {beta}",
                      f"def {le_system} : LinearSystem {23 + depth} := {system}.append (fun i => -{normal} i) (-{beta})"])
        ge_tree, ge_checked = assemble(node[3], path + "0", ge_system, depth + 1)
        le_tree, le_checked = assemble(node[4], path + "1", le_system, depth + 1)
        tree, checked = f"tree{n}", f"checked{n}"
        lines.append(f"def {tree} : ProofTree {22 + depth} := .split {normal} {beta} {ge_tree} {le_tree}")
        lines.append(f"theorem {checked} : CheckTree {system} graph {tree} := ⟨{ge_checked}, {le_checked}⟩")
        stats["splits"] += 1
        return tree, checked

    tree, checked = assemble(packet["tree"], "", "baseSystem", 0)
    lines.extend([f"def tree : ProofTree 22 := {tree}",
                  f"theorem tree_checked : CheckTree baseSystem graph tree := {checked}",
                  "theorem conditional (w : W) (hw : ∀ i, 0 ≤ w i) (hs : baseSystem.Holds w) :\n"
                  "    Good graph w := tree_sound tree baseSystem graph tree_checked w hw hs",
                  "open scoped BigOperators\n"
                  "theorem exact_type (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)\n"
                  "    (hs : ∀ row : Fin 22, 0 ≤ ∑ i : Fin 14,\n"
                  "      (((40 * baseSystem.row row i - baseSystem.beta row : ℤ) : ℝ) * w i)) :\n"
                  "    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧\n"
                  "      (∑ i, t i) = (∑ i, w i) / 2 ∧\n"
                  "      (∑ i, ∑ j, (graph.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25 :=\n"
                  "  conditional w hw hs",
                  "\nend " + namespace + "\n"])
    assembly = output / "Full.lean"
    assembly.write_text("\n\n".join(lines))
    modules.append(source_entry(assembly))
    assert stats["leaves"] == counts[id(packet["tree"])]
    assert stats["splits"] == stats["leaves"] - 1
    manifest = dict(session_id=SESSION, status="COMPLETE_SOURCE_PENDING_LEAN",
                    scope="Complete numerical candidate; all leaves and tree assembly still require strict Lean and fresh kernels",
                    packet=dict(source=args.packet.relative_to(REPO).as_posix(), sha256=source_sha, bytes=len(raw)),
                    statistics=stats, max_leaves_per_shard=args.max_leaves, shard_count=len(cuts),
                    modules=modules, audit_imports=[namespace],
                    audit_names=[namespace + "." + name for name in ["tree_checked", "conditional", "exact_type"]])
    write_json(frozen / "numeric-manifest.json", manifest)
    write_json(HERE / "numeric-manifest.json", manifest)
    write_json(frozen / "leaf-map.json", map_entries)
    write_json(frozen / "shards.json", [dict(module=NS + "." + cut_names[p], path=p,
               leaves=counts[id(n)], depth=len(c)) for n, p, c in cuts])
    print(json.dumps(dict(manifest=str(frozen / "numeric-manifest.json"), shards=len(cuts), **stats)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", type=Path, required=True)
    p.add_argument("--expected-sha256", required=True)
    p.add_argument("--max-leaves", type=int, default=96)
    args = p.parse_args()
    assert 1 <= args.max_leaves <= 128
    args.packet = args.packet.resolve()
    full(args)


if __name__ == "__main__":
    main()
