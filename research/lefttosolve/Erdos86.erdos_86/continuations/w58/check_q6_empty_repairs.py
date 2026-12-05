"""Check extension and one-axis repair counts on the exported empty Q6 graphs.

The Q5 facet catalogue and Q6 maximizer catalogue are inputs to the labelled
weights. Their orbit sizes are checked separately by the two catalogue audits.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from check_q5_dense_catalog import CubeActions
from check_q6_orbit_catalog import INDEX, join_layers, lines, masks_for_statistics


def site_graphs():
    """Between each pair of two-vertex columns list both parallel side edges."""
    columns = []
    for split in range(6):
        parallel = []
        for axis in range(6):
            if axis == split:
                continue
            for x in range(64):
                if x & (1 << split) or x.bit_count() % 2:
                    continue
                y = x ^ (1 << axis)
                w, z = x ^ (1 << split), y ^ (1 << split)
                pair = (1 << INDEX[tuple(sorted((x, y)))]) | (1 << INDEX[tuple(sorted((w, z)))])
                parallel.append((x, y, pair))
        if len(parallel) != 80:
            raise ValueError('incorrect column geometry')
        columns.append(parallel)
    return columns


def axis_gain(graph, counts, columns):
    for size, pairs in zip(counts, columns):
        neighbors = {}
        for u, v, pair in pairs:
            if graph & pair == pair:
                neighbors.setdefault(u, []).append(v)
        right = {}

        def augment(u, seen):
            for v in neighbors[u]:
                if v in seen:
                    continue
                seen.add(v)
                if v not in right or augment(right[v], seen):
                    right[v] = u
                    return True
            return False

        for u in neighbors:
            augment(u, set())
        # The maximum stable set in the bipartite overlap has this size by König.
        if 32 - len(right) > size:
            return True
    return False


def verify(q5, raw, maxima):
    faces, _, axes = masks_for_statistics()
    columns = site_graphs()
    orbit_sizes = {int(mask, 16): int(size) for _, (_, mask, size) in lines(q5)}
    identify = lru_cache(None)(CubeActions().orbit)
    repairs, forward, reverse = Counter(), Counter(), Counter()
    seen = set()
    for lineno, fields in lines(raw):
        graph = join_layers(fields)
        lower, upper, vertical = map(lambda val: int(val, 16), fields)
        counts = [(graph & axis).bit_count() for axis in axes]
        if graph in seen or graph.bit_count() != 131 or min(counts) != vertical.bit_count():
            raise ValueError(f'raw row {lineno} has an invalid marking or edge count')
        seen.add(graph)
        same_orbit = lower.bit_count() == upper.bit_count() and identify(lower)[0] == identify(upper)[0]
        weight = Fraction(6 * orbit_sizes[lower] * (1 if same_orbit else 2), counts.count(min(counts)))
        blocked = graph
        empty = 0
        for face in faces:
            present = (graph & face).bit_count()
            if present == 4:
                raise ValueError(f'raw row {lineno} contains a square')
            if present == 3:
                blocked |= face
            if present == 0:
                empty += 1
        if not empty:
            raise ValueError(f'raw row {lineno} has no empty square')
        additions = 192 - blocked.bit_count()
        if additions:
            kind = 'direct_add'
        elif axis_gain(graph, counts, columns):
            kind = 'axis_exchange_only'
        else:
            kind = 'no_axis_gain'
        repairs[empty, kind] += weight
        forward[empty] += weight * additions
    for lineno, fields in lines(maxima):
        graph, size = int(fields[0], 16), int(fields[1])
        if graph.bit_count() != 132 or any((graph & face).bit_count() not in (1, 2, 3) for face in faces):
            raise ValueError(f'maximizer class {lineno} fails its face check')
        unique = Counter(graph & face for face in faces if (graph & face).bit_count() == 1)
        for i in range(192):
            if (1 << i) & graph:
                reverse[unique[1 << i]] += size
    if any(v.denominator != 1 for v in [*repairs.values(), *forward.values()]):
        raise ValueError('nonintegral labelled total')
    if {k: v for k, v in reverse.items() if k} != forward:
        raise ValueError('labelled extensions disagree with the deletion census')
    return {'input_sha256': {k: sha256(v).hexdigest() for k, v in [('q5_facets', q5), ('empty_raw', raw), ('maxima', maxima)]},
            'marked_empty_triples': len(seen),
            'repair_counts': {str(e): {k: int(v) for (a,k),v in sorted(repairs.items()) if a==e} for e in sorted(forward)},
            'one_edge_extensions_by_empty_faces': dict(sorted(reverse.items()))}


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    for name in ['q5', 'empty_raw', 'maxima']:
        cli.add_argument(name, type=Path)
    opt = cli.parse_args()
    print(json.dumps(verify(opt.q5.read_bytes(), opt.empty_raw.read_bytes(), opt.maxima.read_bytes()), indent=2, sort_keys=True))
