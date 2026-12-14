"""Replay the conditional two-donor reduction using only the Python standard library."""

from collections import Counter
from functools import lru_cache
import json
from pathlib import Path


FULL = (1 << 16) - 1
DONORS = (16383, 24575)
# F is the 16-edge obstruction in W160's two-patterns.json.
F = [(0,3),(0,4),(0,7),(1,4),(1,5),(2,6),(2,7),(3,5),
     (3,6),(3,9),(4,6),(4,9),(6,8),(7,10),(8,10),(9,10)]
CROWN_PAIRS = [(8,9), (11,12), (9,14), (12,15)]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def vega_edges():
    edges = set()
    for x in range(8):
        for y in range(x + 1, 8):
            if 3 <= (y - x) % 8 <= 5:
                edges.add((x, y))
        group = (8, 11) if x < 3 else (9, 12) if x < 6 else (10, 13)
        edges.update((x, y) for y in group)
    for x in range(6):
        edges.add(tuple(sorted((8 + x, 8 + (x + 1) % 6))))
    edges.update((x, 14) for x in (8, 10, 12))
    edges.update((x, 15) for x in (9, 11, 13, 14))
    return edges


def grotzsch_edges():
    edges = []
    for x in range(5):
        edges.extend(((x, (x + 1) % 5), (x + 5, (x + 1) % 5),
                      (x + 5, (x - 1) % 5), (x + 5, 10)))
    return edges


def neighbors(size, edges):
    masks = [0] * size
    for x, y in edges:
        masks[x] |= 1 << y
        masks[y] |= 1 << x
    return masks


def embedding_images(pattern, graph):
    """All image sets of injective edge-preserving maps; extra host edges are allowed."""
    pattern_adj = neighbors(11, pattern)
    order = []
    while len(order) < 11:
        used = sum(1 << v for v in order)
        order.append(max(bits(2047 ^ used), key=lambda v:
                         ((pattern_adj[v] & used).bit_count(), pattern_adj[v].bit_count(), -v)))
    host = neighbors(16, graph)
    earlier = {x: [y for y in order[:k] if pattern_adj[x] >> y & 1]
               for k, x in enumerate(order)}
    images, assignment = set(), [0] * 11

    def visit(index, used):
        if index == len(order):
            images.add(used)
            return
        x = order[index]
        allowed = FULL ^ used
        for y in earlier[x]:
            allowed &= host[assignment[y]]
        for target in bits(allowed):
            assignment[x] = target
            visit(index + 1, used | (1 << target))

    visit(0, 0)
    return images


def upward_closure(images):
    present = bytearray(FULL + 1)
    for m in images:
        present[m] = 1
    for v in range(16):
        bit = 1 << v
        for m in range(FULL + 1):
            if m & bit:
                present[m] |= present[m ^ bit]
    return present


def hom_exists(source, target, graph):
    """Complete finite-domain search for negative homomorphism checks."""
    graph_adj = neighbors(16, graph)
    vertices = tuple(bits(source))
    source_neighbors = {x: tuple(bits(graph_adj[x] & source)) for x in vertices}

    @lru_cache(None)
    def neighbor_union(domain):
        allowed = 0
        for x in bits(domain):
            allowed |= graph_adj[x] & target
        return allowed

    def search(domains):
        queue = list(vertices)
        while queue:
            x = queue.pop()
            allowed = neighbor_union(domains[x])
            for y in source_neighbors[x]:
                new = domains[y] & allowed
                if not new:
                    return False
                if new != domains[y]:
                    domains[y] = new
                    queue.append(y)
        candidates = [x for x in vertices if domains[x].bit_count() > 1]
        if not candidates:
            return True
        x = min(candidates, key=lambda v: (domains[v].bit_count(), -len(source_neighbors[v])))
        for destination in bits(domains[x]):
            child = domains.copy()
            child[x] = 1 << destination
            if search(child):
                return True
        return False

    return search([target if source >> i & 1 else 0 for i in range(16)])


def check_map(row, graph):
    source, target, image = row['source'], row['target'], row['image']
    require(target in DONORS and len(image) == 16, "invalid target or map length")
    for i, v in enumerate(image):
        active = bool(source >> i & 1)
        require((v is not None) == active, "active vertex mismatch")
        if active:
            require(type(v) is int and 0 <= v < 16 and target >> v & 1, "image outside donor")
    for u, v in graph:
        if source >> u & 1 and source >> v & 1:
            require(tuple(sorted((image[u], image[v]))) in graph, f"source edge {(u, v)} lost")
    core_image = sorted({v for v in image[:8] if v is not None})
    require(core_image == row['core_image'], "incorrect core image")


def main():
    packet = json.loads(Path(__file__).with_name('maps.json').read_bytes())
    require(tuple(packet['donors']) == DONORS, "unexpected donor pair")
    graph = vega_edges()
    require(len(graph) == 41, "unexpected registered graph")
    f_images = embedding_images(F, graph)
    g_images = embedding_images(grotzsch_edges(), graph)
    has_f, has_g = upward_closure(f_images), upward_closure(g_images)
    f_only = {s for s in range(FULL + 1) if has_f[s] and not has_g[s]}
    coarse = {s for s in f_only if s & 255 and
              all(s & (1 << x | 1 << y) for x, y in CROWN_PAIRS)}
    maxima = {s for s in f_only if all((s | (1 << v)) not in f_only for v in bits(FULL ^ s))}
    rows = packet['maps']
    require({r['source'] for r in rows} == maxima and len(rows) == len(maxima),
            "a maximal F-only support is missing or duplicated")
    for row in rows:
        check_map(row, graph)

    core_images = {(row["target"], tuple(row["core_image"])) for row in rows}
    require(core_images == {(16383, tuple(range(8))), (16383, (4,9,12)),
                            (24575, tuple(range(8))), (24575, (1,2,3,4,5,6,7,9))},
            "incorrect heavy-domain list")
    image_domains = {(row["target"], tuple(row["core_image"])):
                     sum(1 << vertex for vertex in set(row["image"]) if vertex is not None)
                     for row in rows}
    require([image_domains[key] for key in sorted(image_domains)] ==
            [16383, 16342, 24575, 24574], "incorrect image supports")
    for row in rows:
        key = row["target"], tuple(row["core_image"])
        require(sum(1 << v for v in set(row["image"]) if v is not None) == image_domains[key],
                "row has a different image support")
    reflection = packet['D0_star_automorphism']
    require(sorted(reflection) == list(range(14)), "invalid reflection")
    require({reflection[i] for i in (1,8,11)} == {4,9,12}, "unexpected star image")
    require(all(tuple(sorted((reflection[a], reflection[b]))) in graph
                for a, b in graph if b < 14), "invalid reflected edge")
    for s in f_only:
        require(any(s & row['source'] == s for row in rows), "uncertified support")
    # An omitted image vertex gives a map into one of these single-vertex deletions.
    for donor in DONORS:
        for v in bits(donor):
            require(not hom_exists(donor, donor ^ (1 << v), graph), "donor is reducible")
    for a, b in (DONORS, DONORS[::-1]):
        require(not hom_exists(a, b, graph), "the two donors are homomorphically comparable")
    require((len(f_images), len(g_images), len(f_only), len(coarse), len(maxima)) ==
            (96, 22, 598, 554, 13), "incorrect classification")
    print(json.dumps({"source_edges": len(graph), "F_images": len(f_images),
                      "Grotzsch_images": len(g_images), "F_only": len(f_only),
                      "coarse_F_only": len(coarse), "maximal_sources": sorted(maxima),
                      "coarse_by_size": dict(sorted(Counter(s.bit_count() for s in coarse).items())),
                      "verified_donor_maps": len(rows), "two_incomparable_cores": list(DONORS),
                      "checked_single_vertex_deletions": 28,
                      "heavy_domains": [{"donor": d, "vertices": list(k),
                                         "image_support": image_domains[d,k]}
                                        for d,k in sorted(core_images)]}, indent=2))


if __name__ == '__main__':
    main()
