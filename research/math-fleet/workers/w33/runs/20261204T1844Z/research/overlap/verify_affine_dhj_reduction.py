"""Independent finite check of the DHJ-line to affine-C4 reduction.

This checks a finite algebraic implication and the supplied q=64 witness.
It does not prove, implement, or approximate the density Hales--Jewett
theorem. Only Python's standard library is used.
"""

import hashlib
import itertools
import json
import pathlib
import sys


def line_pairs(template):
    """Letters 0,1,2,3 mean 00,01,10,11; 4 is the wildcard."""
    result = []
    for letter in range(4):
        x = 0
        y = 0
        for i, value in enumerate(template):
            v = letter if value == 4 else value
            x |= (v >> 1) << i
            y |= (v & 1) << i
        result.append((x, y))
    return result


def main():
    directory = pathlib.Path(__file__).resolve().parent
    dimension_checks = []
    witness_templates = []
    for m in range(1, 8):
        count = 0
        loop_free = 0
        for template in itertools.product(range(5), repeat=m):
            if 4 not in template:
                continue
            count += 1
            pairs = line_pairs(template)
            t = sum(1 << i for i, value in enumerate(template) if value == 4)
            x, y = pairs[0]
            assert t != 0 and (x & t) == 0 and (y & t) == 0
            assert pairs == [(x, y), (x, y ^ t), (x ^ t, y), (x ^ t, y ^ t)]
            if any(a == b for a, b in pairs):
                continue
            loop_free += 1
            vertices = [x, y, x ^ t, y ^ t]
            assert len(set(vertices)) == 4
            assert vertices[0] ^ vertices[1] ^ vertices[2] ^ vertices[3] == 0
            a = x ^ y
            assert a != 0 and a != t
            assert set(vertices) == {x, x ^ a, x ^ t, x ^ a ^ t}
            cycle_edges = {frozenset((vertices[i], vertices[(i + 1) % 4]))
                           for i in range(4)}
            assert cycle_edges == {frozenset(edge) for edge in pairs}
            assert len(cycle_edges) == 4
            if m == 6:
                witness_templates.append(pairs)
        assert count == 5 ** m - 4 ** m
        assert loop_free == 5 ** m - 4 ** m - 3 ** m + 2 ** m
        dimension_checks.append({"dimension": m, "templates": count,
                                 "loop_free_affine_cycles": loop_free})

    witness_file = directory / "affine-q64-minvar-positive-D.json"
    witness_bytes = witness_file.read_bytes()
    witness = json.loads(witness_bytes)
    adjacency = witness["adjacency_masks"]
    assert len(adjacency) == 64
    for x in range(64):
        assert ((adjacency[x] >> x) & 1) == 0
        for y in range(64):
            assert ((adjacency[x] >> y) & 1) == ((adjacency[y] >> x) & 1)
    edges = sum(row.bit_count() for row in adjacency) // 2
    assert edges == 753
    lines = sum(all((adjacency[x] >> y) & 1 for x, y in pairs)
                for pairs in witness_templates)
    assert lines == 0
    payload = {
        "dimension_checks": dimension_checks,
        "witness": {
            "path": str(witness_file.relative_to(pathlib.Path.cwd())),
            "sha256": hashlib.sha256(witness_bytes).hexdigest(),
            "vertices": 64,
            "edges": edges,
            "ordered_support_size": 2 * edges,
            "word_space_size": 4 ** 6,
            "nondegenerate_line_templates_checked": len(witness_templates),
            "contained_combinatorial_lines": lines,
        },
        "scope": "Finite reduction checks only; asymptotic theorem uses published DHJ(4).",
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    output = {
        "command": "python w33-research/overlap/verify_affine_dhj_reduction.py",
        "python": sys.version.split()[0],
        "exit_status": 0,
        "payload_sha256": hashlib.sha256(encoded).hexdigest(),
        "result": payload,
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
