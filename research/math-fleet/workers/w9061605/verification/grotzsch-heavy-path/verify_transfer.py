"""Verify the seventy-six Grötzsch-only Vega16 supports and their heavy-path transfer."""
from collections import Counter
import json
from pathlib import Path

from verify import (CROWN_PAIRS, F, bits, embedding_images, grotzsch_edges,
                    require, upward_closure, vega_edges)

HERE = Path(__file__).resolve().parent


def check():
    source = vega_edges()
    graph = {tuple(sorted(edge)) for edge in grotzsch_edges()}
    data = json.loads((HERE / "graph.json").read_text())
    require(data["vertices"] == list(range(11)), "wrong Grötzsch labelling")
    require({tuple(sorted(edge)) for edge in data["edges"]} == graph, "wrong Grötzsch edges")
    path = {7, 1, 0, 9}
    symmetry = [((1 - i) % 5 if i < 5 else 5 + (1 - (i - 5)) % 5) for i in range(10)] + [10]
    require(set(symmetry) == set(range(11)) and symmetry[0] == 1 and symmetry[1] == 0 and
            {symmetry[i] for i in path} == path and
            {tuple(sorted((symmetry[a], symmetry[b]))) for a, b in graph} == graph,
            "weight order is unjustified")
    paths = {frozenset((i // 5) * 5 + (rotation + sign * (i % 5)) % 5 for i in path)
             for rotation in range(5) for sign in (1, -1)}
    f_img = upward_closure(embedding_images(F, source))
    g_img = upward_closure(embedding_images(list(graph), source))
    cases = {s for s in range(1 << 16) if g_img[s] and not f_img[s]}
    require(all(s & 255 and all(s & ((1 << i) | (1 << j)) for i, j in CROWN_PAIRS)
                for s in cases), "a support fails the coarse registry conditions")
    maxima = {s for s in cases if not any(s < t and (s & t) == s for t in cases)}
    archived = json.loads((HERE / "maps.json").read_text())["g_only_maxima"]
    require(maxima == {row["mask"] for row in archived} and len(archived) == len(maxima),
            "incomplete maximal graph maps")
    restrictions = 0
    path_counts = Counter()
    for mask in sorted(cases):
        found = 0
        for row in archived:
            if mask & row["mask"] != mask:
                continue
            f = row["map"]
            require(len(f) == 16 and set(f) <= set(range(11)), "invalid map")
            require(all(tuple(sorted((f[i], f[j]))) in graph
                        for i, j in source if (mask >> i) & (mask >> j) & 1), "edge map failure")
            image = frozenset(f[i] for i in bits(mask & 255))
            require(image in paths and all(f[i] not in image for i in bits(mask & ~255)),
                    "failure of exact path fibre")
            path_counts[tuple(sorted(image))] += 1
            found += 1
        require(found > 0, "support has no transferable map")
        restrictions += found
    require((len(cases), len(maxima), restrictions) == (76, 14, 104), "support count mismatch")
    return {"Vega16_edges": len(source), "Grotzsch_edges": len(graph), "maximal_maps": len(maxima),
            "masks": len(cases), "map_restrictions": restrictions,
            "masks_by_size": dict(sorted(Counter(s.bit_count() for s in cases).items())),
            "path_fibres": {",".join(map(str, k)): v for k, v in sorted(path_counts.items())},
            "order_symmetry": symmetry}

if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
