"""Measure exact active-face reconstruction of certificate weights.

Session sess-20261211-2255-82f0. Original leaf geometry and complete signed
paths are retained. The linear system comprises exactly zero coefficient
residuals and unit half-mixture mass. Free variables, if any, are stored;
pivot variables are reconstructed over the rationals and must equal every
original weight. This is encoding research, not a Lean acceptance, and the
canonical full certificate is never rewritten.
"""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from functools import lru_cache
import argparse
import hashlib
import json
import time

import compress_common_grid as C

PACKET_SHA = "41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943"


def varint_size(value):
    assert type(value) is int and value >= 0
    return max(1, (value.bit_length() + 6) // 7)


def weights_of(node):
    terms, halves, squares = node[1]
    return [F(t[2]) for t in terms] + [F(s[1]) for s in squares] + [F(h[2]) for h in halves]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packet", required=True, type=Path)
    cli.add_argument("--output", required=True, type=Path)
    cli.add_argument("--limit", type=int, default=8)
    cli.add_argument("--indices", help="Comma-separated exact DFS leaf indices; overrides limit")
    opts = cli.parse_args()
    started = time.perf_counter()
    raw = opts.packet.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PACKET_SHA
    packet = json.loads(raw)
    assert packet["alpha"] == "2/5" and packet["orientation"] == []
    G = C.G
    base = [(tuple(-x for x in G.bits(mask)), -F(2, 5)) for mask in G.MAXIMAL]
    base.append((tuple(int(v in G.HEAVY) for v in G.LABELS), F(1, 2)))
    leaves = []

    def walk(node, rows, path):
        if node[0] == "b":
            _, a, b, left, right = node
            a, b = tuple(a), F(b)
            walk(left, rows + [(a, b)], path + [[list(a), str(b)]])
            walk(right, rows + [(tuple(-x for x in a), -b)],
                 path + [[[-x for x in a], str(-b)]])
        else:
            assert node[0] == "q"
            leaves.append((node, rows, path))

    walk(packet["tree"], base, [])
    assert len(leaves) == 1694
    if opts.indices:
        selected = [int(i) for i in opts.indices.split(",")]
    else:
        selected = sorted(range(len(leaves)), key=lambda i: (
            max(len(str(q.denominator)) for q in weights_of(leaves[i][0])),
            len(json.dumps(leaves[i][0], separators=(",", ":")))) , reverse=True)[:opts.limit]
    assert len(set(selected)) == len(selected) and all(0 <= i < len(leaves) for i in selected)
    import sympy as sp
    energy = lru_cache(None)(C.energy)
    target = tuple(q / 25 for q in C.product(G.ONE, G.ONE))
    results = []
    for index in selected:
        tick = time.perf_counter()
        node, rows, path = leaves[index]
        terms, halves, squares = node[1]
        normals = G.EYE + tuple(tuple(F(x) - b for x in a) for a, b in rows)
        columns = [C.product(normals[i], normals[j]) for i, j, _ in terms]
        columns += [C.product(tuple(map(F, normal)), tuple(map(F, normal))) for normal, _ in squares]
        columns += [energy(h[0], h[1]) for h in halves]
        values = weights_of(node)
        hstart = len(terms) + len(squares)
        assert all(v >= 0 for v in values) and all(v > 0 for v in values[hstart:])
        assert sum(values[hstart:]) == 1
        residual = [t - sum(v * col[k] for v, col in zip(values, columns)) for k, t in enumerate(target)]
        assert all(v >= 0 for v in residual)
        zero = [k for k, v in enumerate(residual) if not v]
        equations = [[col[k] for col in columns] + [target[k]] for k in zero]
        equations.append([F(i >= hstart) for i in range(len(values))] + [F(1)])
        integer_rows = []
        for row in equations:
            d = lcm(*(x.denominator for x in row))
            integer_rows.append([int(x * d) for x in row])
        reduced, pivots = sp.Matrix(integer_rows).rref()
        assert len(values) not in pivots
        free = [i for i in range(len(values)) if i not in pivots]
        decoded = [F(0)] * len(values)
        for i in free:
            decoded[i] = values[i]
        for row, pivot in enumerate(pivots):
            decoded[pivot] = F(reduced[row, -1]) - sum(F(reduced[row, j]) * decoded[j] for j in free)
        assert decoded == values, "Reject any coefficient change"
        denominator = lcm(*(q.denominator for q in values))
        nums = [int(q * denominator) for q in values]
        old_varint = varint_size(denominator) + sum(varint_size(n) for n in nums)
        zero_bits = sum(1 << k for k in zero)
        free_den = lcm(*(values[j].denominator for j in free)) if free else 1
        new_varint = varint_size(zero_bits) + varint_size(len(free)) + varint_size(free_den)
        new_varint += sum(varint_size(j) + varint_size(int(values[j] * free_den)) for j in free)
        descriptor = {"zero_coefficient_bitmask": str(zero_bits),
                      "free_weights": [[j, str(values[j])] for j in free]}
        item = {"leaf_index": index, "variables": len(values),
                "zero_residual_equations": len(zero), "rank": len(pivots),
                "free_variables": len(free), "decoded_weights_exactly_equal_original": True,
                "old_common_integer_weight_varint_bytes": old_varint,
                "basis_descriptor_varint_bytes": new_varint,
                "common_denominator_digits": len(str(denominator)),
                "matrix_max_absolute_entry": max(abs(x) for row in integer_rows for x in row),
                "elapsed_seconds": time.perf_counter() - tick,
                "original_leaf_sha256": hashlib.sha256(json.dumps(node, separators=(",", ":")).encode()).hexdigest(),
                "signed_path_sha256": hashlib.sha256(json.dumps(path, separators=(",", ":")).encode()).hexdigest(),
                "descriptor": descriptor}
        results.append(item)
        if len(selected) <= 10 or len(results) % 25 == 0:
            print(json.dumps({"processed": len(results), "selected": len(selected),
                              **{k: v for k, v in item.items() if k != "descriptor"}}), flush=True)
    source_paths = [Path(__file__), Path(C.__file__), Path(G.__file__)]
    report = {"kind": "EXACT_ACTIVE_FACE_WEIGHT_ENCODING_RESEARCH",
              "session_id": "sess-20261211-2255-82f0", "packet_sha256": PACKET_SHA,
              "canonical_packet_modified": False, "lean_acceptance": False,
              "kernel_runtime_tested": False,
              "complete_packet_encoding_claimed": False,
              "source_bindings": [{"path": str(p), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in source_paths],
              "selected_leaf_indices": selected, "leaves": results,
              "elapsed_seconds": time.perf_counter() - started}
    opts.output.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"report": str(opts.output), "sha256": hashlib.sha256(opts.output.read_bytes()).hexdigest(),
                      "leaves": len(results), "elapsed_seconds": report["elapsed_seconds"]}), flush=True)


if __name__ == "__main__":
    main()
