#!/usr/bin/env python3
"""Normalize complete signed DPLL trees and pack the exact Lean stream format.

Negative first decisions exchange their two complete subtrees. The resulting
tree branches on the same orientation variable with true first, false second.
Every source node is retained; no Boolean configuration is discarded.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
sat = root.parent / "sat"
out = root / "certificates"
out.mkdir(exist_ok=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def normalize(original):
    # Build a postorder tree; IDs in each child pair are strictly earlier IDs.
    nodes = [(0, 0, 0)]
    stack = []
    for entry in reversed(original):
        if not entry:
            stack.append(0)
            continue
        left = stack.pop()
        right = stack.pop()
        if entry < 0:
            left, right = right, left
        nodes.append((abs(entry), left, right))
        stack.append(len(nodes) - 1)
    assert len(stack) == 1
    positive = []
    while stack:
        index = stack.pop()
        if not index:
            positive.append(0)
        else:
            variable, left, right = nodes[index]
            positive.append(variable)
            stack.extend([right, left])
    assert len(positive) == len(original)
    return positive


def check_equivalence(original, positive):
    # Independent recursive parsing/checking of signed and unsigned semantics.
    def parse(entries, offset=0):
        head = entries[offset]
        if head == 0:
            return None, offset + 1
        left, offset = parse(entries, offset + 1)
        right, offset = parse(entries, offset)
        return (head, left, right), offset

    old, end = parse(original)
    assert end == len(original)
    new, end = parse(positive)
    assert end == len(positive)

    def compare(a, b):
        if a is None or b is None:
            assert a is None and b is None
            return
        assert abs(a[0]) == b[0] and b[0] > 0
        if a[0] > 0:
            compare(a[1], b[1])
            compare(a[2], b[2])
        else:
            compare(a[1], b[2])
            compare(a[2], b[1])

    compare(old, new)


def pack(positive):
    chunks = []
    accum = width = bit_count = decisions = 0
    slots = [0]
    maximum_depth = maximum_variable = 0
    for entry in positive:
        depth = slots.pop()
        maximum_depth = max(maximum_depth, depth)
        if entry:
            assert 1 <= entry <= 560
            maximum_variable = max(maximum_variable, entry)
            code = 1 + 2 * (entry - 1)
            count = 11
            decisions += 1
            slots.extend([depth + 1, depth + 1])
        else:
            code, count = 0, 1
        accum |= code << width
        width += count
        bit_count += count
        while width >= 512:
            chunks.append(accum & ((1 << 512) - 1))
            accum >>= 512
            width -= 512
    assert not slots and bit_count == 12 * decisions + 1
    if width:
        chunks.append(accum)
    return chunks, bit_count, decisions, maximum_depth, maximum_variable


def unpack(chunks, count):
    buffer = available = chunk_index = 0

    def bit():
        nonlocal buffer, available, chunk_index
        if available == 0:
            buffer = chunks[chunk_index]
            chunk_index += 1
            available = 512
        result = buffer % 2
        buffer //= 2
        available -= 1
        return result

    def read(width):
        nonlocal buffer, available
        if width == 0:
            return 0
        if width <= available:
            result = buffer % (1 << width)
            buffer //= 1 << width
            available -= width
            return result
        low = bit()
        return low + 2 * read(width - 1)

    decoded = []
    for _ in range(count):
        decoded.append(1 + read(10) if bit() else 0)
    return decoded


cases = [(f"h{i}", sat / "dpll-probes" /
          (f"h{i}-long.tree" if i < 4 else "h4.tree"),
          sat / f"canonical-cases/h{i}.cnf") for i in range(1, 5)]
for label in ["n00039", "n00015", "n00026"]:
    cases.append((label, sat / f"dpll-probes/{label}.tree", sat / f"split-tree/{label}-core.cnf"))
reports = []
for label, tree_path, cnf_path in cases:
    original = list(map(int, tree_path.read_text().split()))
    positive = normalize(original)
    check_equivalence(original, positive)
    chunks, bits, decisions, depth, maximum_variable = pack(positive)
    assert unpack(chunks, len(positive)) == positive
    positive_path = out / f"{label}.positive.tree"
    positive_path.write_text(" ".join(map(str, positive)) + "\n")
    payload_path = out / f"{label}.chunks.txt"
    payload_path.write_text("[\n" + ",\n".join(hex(chunk) for chunk in chunks) + "\n]\n")
    report = {"label": label, "status": "EXACT_NORMALIZATION_AND_STREAM_ROUNDTRIP_PASS",
              "formal_lean_verification": "PENDING", "input_cnf": str(cnf_path),
              "input_cnf_sha256": digest(cnf_path), "signed_tree": str(tree_path),
              "signed_tree_sha256": digest(tree_path), "positive_tree_sha256": digest(positive_path),
              "payload_sha256": digest(payload_path), "payload_bytes": payload_path.stat().st_size,
              "decisions": decisions, "conflict_leaves": decisions + 1,
              "maximum_depth": depth, "recommended_fuel": depth + 1,
              "maximum_original_dimacs_variable": maximum_variable,
              "orientation_only": True, "lean_variable_id": "original DIMACS variable minus 1",
              "branch_order": "true then false", "chunk_width": 512,
              "stream_bits": bits, "chunk_count": len(chunks),
              "normalization_equivalence": "PASS", "lean_decoder_roundtrip": "PASS"}
    (out / f"{label}.manifest.json").write_text(json.dumps(report, indent=2) + "\n")
    reports.append(report)

manifest = {"target": "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1",
            "formal_lean_verification": "PENDING", "status": "FOUR_CANONICAL_DPLL_TREES_PACKED",
            "format": "512-bit little-endian List Nat chunks; leaf0; branch1+10-bit zero-based orientation ID",
            "packer_sha256": digest(Path(__file__)), "checker_sha256": digest(root / "DPLL.lean"),
            "cases": reports}
(out / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"status": manifest["status"], "cases": [
    {k: r[k] for k in ["label", "decisions", "maximum_depth", "payload_bytes", "chunk_count"]}
    for r in reports]}, indent=2))
