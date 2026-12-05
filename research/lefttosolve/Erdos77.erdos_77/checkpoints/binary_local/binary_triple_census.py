"""Count blue triangle exceptions and compare them with the additive-line formula."""

from itertools import combinations
from math import comb
from pathlib import Path
import json


def enumerate_triples(m):
    q = 2 ** m
    vertices = range(1, q)
    blue = {
        u: sum(1 << v for v in vertices if u != v and (u & v).bit_count() % 2 == 0)
        for u in vertices
    }
    red = {u: ((1 << q) - 2) ^ (1 << u) ^ blue[u] for u in vertices}
    full_scan = m <= 7
    if full_scan:
        triples = combinations(vertices, 3)
    else:
        triples = ((u, v, u ^ v) for u, v in combinations(vertices, 2) if v < (u ^ v))
    overloaded_blue = 0
    bad_any_color = 0
    visited = 0
    for u, v, w in triples:
        visited += 1
        triple_blue = (blue[u] >> v) & (blue[u] >> w) & (blue[v] >> w) & 1
        if triple_blue and 8 * (blue[u] & blue[v] & blue[w]).bit_count() > q:
            assert w == u ^ v
            overloaded_blue += 1
        for left in (blue, red):
            for middle in (blue, red):
                pair = left[u] & middle[v]
                if any(8 * (pair & right[w]).bit_count() > q for right in (blue, red)):
                    assert w == u ^ v
                    bad_any_color += 1
                    break
            else:
                continue
            break
    if m >= 6:
        half = q // 2
        predicted = ((half - 1) * (half // 2 - 2) if m % 2 else
                     (half - 2) * (half // 2 - 1)) // 6
        assert overloaded_blue == predicted
    return {
        "dimension": m, "vertices": q - 1, "all_unordered_triples": comb(q - 1, 3),
        "scan": "all triples" if full_scan else "all additive triples",
        "visited": visited, "overloaded_blue_triangles": overloaded_blue,
        "triples_with_an_overloaded_color_pattern": bad_any_color,
    }


def main():
    result = {
        "threshold": "common neighborhood strictly greater than one eighth of the full binary cube",
        "scope": "Complete unfiltered scans at dimensions 3 through 7. At dimensions 8 and 9, the Lean classification reduces the search to additive triples.",
        "dimensions": [enumerate_triples(m) for m in range(3, 10)],
    }
    Path(__file__).with_name("binary_triple_census.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
