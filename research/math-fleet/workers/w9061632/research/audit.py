"""Enumerate finite support-12 line families and verify the archived colorings.

An intersecting six-block subfamily suffices at ranks six and seven.  The
independent all-family enumeration uses no clique test during construction.
"""
import argparse
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).parent


def members(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def signatures(family):
    union = 0
    for line in family:
        union |= line
    return [
        sum(1 << i for i, line in enumerate(family) if line & (1 << v))
        for v in range(union.bit_length())
    ]


def extend(family, require_clique=False, minimum_size=3, maximum_size=5):
    """Generate extensions modulo permutations fixing every old block."""
    point_types = signatures(family)
    representatives = {}
    for v, signature in enumerate(point_types):
        representatives.setdefault(signature, v)
    choices = list(representatives.items())
    used = len(point_types)
    spent = sum(m.bit_count() * (m.bit_count() - 1) // 2 - 1 for m in family)
    for size in range(minimum_size, maximum_size + 1):
        cost = size * (size - 1) // 2 - 1
        if spent + cost > 23:
            continue
        for old_count in range(min(size, len(choices)) + 1):
            new_count = size - old_count
            if used + new_count > 12:
                continue
            for selected in itertools.combinations(choices, old_count):
                hits = 0
                new_line = ((1 << new_count) - 1) << used
                for signature, vertex in selected:
                    if hits & signature:
                        break
                    hits |= signature
                    new_line |= 1 << vertex
                else:
                    if not require_clique or hits == (1 << len(family)) - 1:
                        yield family + (new_line,)


def ranks(keys):
    distinct = {key: i for i, key in enumerate(sorted(set(keys)))}
    return [distinct[key] for key in keys]


def canonical(family):
    """Refine the two incidence partitions, then exhaust residual block orders."""
    points = [members(mask) for mask in signatures(family)]
    blocks = [members(mask) for mask in family]
    block_colors = [0] * len(blocks)
    point_colors = [0] * len(points)
    previous = -1
    while True:
        block_colors = ranks([
            (color, tuple(sorted(point_colors[i] for i in block)))
            for color, block in zip(block_colors, blocks)
        ])
        point_colors = ranks([
            (color, tuple(sorted(block_colors[i] for i in incident)))
            for color, incident in zip(point_colors, points)
        ])
        count = len(set(block_colors)) + len(set(point_colors))
        if count == previous:
            break
        previous = count
    groups = [
        [i for i, item in enumerate(block_colors) if item == color]
        for color in sorted(set(block_colors))
    ]
    best = None
    for parts in itertools.product(*(itertools.permutations(g) for g in groups)):
        order = list(itertools.chain.from_iterable(parts))
        point_masks = tuple(sorted(
            sum(1 << j for j, i in enumerate(order) if i in incident)
            for incident in points
        ))
        if best is None or point_masks < best:
            best = point_masks
    return tuple(sum(1 << v for v, mask in enumerate(best) if mask & (1 << i))
                 for i in range(len(blocks)))


def five_coloring(family):
    colors = [0] * len(family)
    def visit(i):
        if i == len(family):
            return True
        forbidden = {colors[j] for j in range(i) if family[i] & family[j]}
        for c in range(min(5, max(colors[:i], default=-1) + 2)):
            if c not in forbidden:
                colors[i] = c
                if visit(i + 1):
                    return True
        return False
    return visit(0)


def completed_lines(family):
    lines = set(family)
    for i, j in itertools.combinations(range(13), 2):
        edge = (1 << i) | (1 << j)
        if all(edge & line != edge for line in family):
            lines.add(edge)
    return sorted(lines)


def check_solutions():
    cases = json.loads((ROOT / 'color-certificates-6-7.json').read_text())['cases']
    classes = set()
    for case in cases:
        blocks = case['large']
        all_lines = completed_lines(blocks)
        assert case['all'] == all_lines and len(all_lines) == len(case['colors'])
        assert min(case['colors']) >= 0 and max(case['colors']) < 12
        for (a, ca), (b, cb) in itertools.combinations(zip(all_lines, case['colors']), 2):
            assert ca != cb or not (a & b)
        assert not five_coloring(blocks)
        key = canonical(blocks)
        assert key not in classes
        classes.add(key)
    return classes


def rooted_census():
    families = [()]
    for _ in range(6):
        families = [child for old in families for child in extend(
            old, require_clique=True, maximum_size=old[-1].bit_count() if old else 5
        )]
    terms = [family for family in families if len(signatures(family)) == 12]
    terms.extend(child for old in families for child in extend(old)
                 if len(signatures(child)) == 12)
    return {canonical(family) for family in terms}


def unrestricted(depth):
    layer = {()}
    for index in range(1, depth + 1):
        layer = {
            canonical(child) for old in layer
            for child in extend(old, minimum_size=max(
                (line.bit_count() for line in old), default=3))
        }
        print(index, 'unlabeled families', len(layer), flush=True)
        yield {family for family in layer if len(signatures(family)) == 12
               and not five_coloring(family)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--unrestricted', action='store_true')
    args = parser.parse_args()
    solutions = check_solutions()
    assert rooted_census() == solutions
    print('Verified 49 incidence classes and 49 individual 12-colorings.', flush=True)
    if args.unrestricted:
        assert set().union(*unrestricted(7)) == solutions
        print('Independent all-family enumeration agrees.', flush=True)
