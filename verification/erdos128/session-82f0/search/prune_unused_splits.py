"""Remove a split when one complete child never uses its extra assumption.

Session sess-20261211-2255-82f0. The fixed donor has13 coordinates,20
maximal-independent-set rows and1 heavy row. Every removed row is absent
from all positive product multipliers and all nonzero capacity dual terms
of the chosen complete child. Square terms are unconditional. Surviving
indices are shifted exactly once. Final whole-domain packets still require
the two unchanged exact q checkers; an OPEN subtree is never certified here.
"""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

BASE_NORMALS = 34
BASE_DUAL_ROWS = 22


def zero_clean(node):
    if node[0] == 'OPEN':
        return node
    if node[0] == 'b':
        return node[:3]+[zero_clean(node[3]), zero_clean(node[4])]
    assert node[0] in ('r', 'q')
    products, halves, *squares = node[1]
    products = [x for x in products if F(x[2])]
    halves = [[m, p, q, [x for x in lo if F(x[1])], [x for x in hi if F(x[1])]]
              for m, p, q, lo, hi in halves]
    rest = [[x for x in squares[0] if F(x[1])]] if squares else []
    return [node[0], [products, halves]+rest]


def uses_row(node, depth):
    if node[0] == 'OPEN':
        return True
    if node[0] == 'b':
        return uses_row(node[3], depth) or uses_row(node[4], depth)
    products, halves, *_ = node[1]
    norm, dual = BASE_NORMALS+depth, BASE_DUAL_ROWS+depth
    return (any(i == norm or j == norm for i, j, _ in products)
            or any(i == dual for _, _, _, lo, hi in halves for i, _ in lo+hi))


def drop_row(node, depth):
    assert node[0] != 'OPEN'
    if node[0] == 'b':
        return node[:3]+[drop_row(node[3], depth), drop_row(node[4], depth)]
    products, halves, *squares = node[1]
    norm, dual = BASE_NORMALS+depth, BASE_DUAL_ROWS+depth

    def rename(i, removed):
        assert i != removed
        return i-int(i > removed)

    products = [[rename(i, norm), rename(j, norm), q] for i, j, q in products]
    halves = [[m, p, q, [[rename(i, dual), v] for i, v in lo],
                          [[rename(i, dual), v] for i, v in hi]]
              for m, p, q, lo, hi in halves]
    return [node[0], [products, halves]+squares]


def stats(node):
    if node[0] == 'OPEN':
        return {'leaves': 0, 'splits': 0, 'open': 1, 'depth': 0}
    if node[0] != 'b':
        return {'leaves': 1, 'splits': 0, 'open': 0, 'depth': 0}
    a, b = stats(node[3]), stats(node[4])
    return {'leaves': a['leaves']+b['leaves'], 'splits': a['splits']+b['splits']+1,
            'open': a['open']+b['open'], 'depth': max(a['depth'], b['depth'])+1}


def prune(node, depth, events):
    if node[0] != 'b':
        return node
    left, right = prune(node[3], depth+1, events), prune(node[4], depth+1, events)
    choices = [(side, child) for side, child in (('ge', left), ('le', right))
               if not uses_row(child, depth)]
    if choices:
        side, child = min(choices, key=lambda item: len(json.dumps(item[1], separators=(',', ':'))))
        events.append({'removed_at_depth': depth, 'normal': node[1], 'threshold': node[2],
                       'retained_side': side, 'discarded_open': stats(right if side == 'ge' else left)['open']})
        return drop_row(child, depth)
    return node[:3]+[left, right]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('input', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    raw = args.input.read_bytes()
    data = json.loads(gzip.decompress(raw) if args.input.suffix == '.gz' else raw)
    if data.get('kind') == 'PARTIAL_SEARCH_WITH_OPEN_FRONTIER':
        records = {r['source_record_filename']: r for r in data['records']}

        def expand(node):
            if node[0] == 'candidate_leaf':
                return records[node[1]]['tree']
            if node[0] == 'b':
                return node[:3]+[expand(node[3]), expand(node[4])]
            assert node[0] == 'OPEN'
            return node

        tree = expand(data['skeleton'])
    else:
        assert data['orientation'] == []
        tree = data['tree']
    before = stats(tree)
    events = []
    tree = prune(zero_clean(tree), 0, events)
    after = stats(tree)
    packet = {'alpha': data['alpha'], 'orientation': [], 'tree': tree}
    if after['open']:
        packet['kind'] = 'PARTIAL_SEARCH_WITH_OPEN_NODES'
        packet['full_domain_proved'] = False
    output = json.dumps(packet, separators=(',', ':')).encode()
    args.output.write_bytes(output)
    report = {'input': str(args.input), 'input_sha256': hashlib.sha256(raw).hexdigest(),
              'output': str(args.output), 'output_sha256': hashlib.sha256(output).hexdigest(),
              'output_bytes': len(output), 'before': before, 'after': after,
              'removed_splits': events, 'exact_verification_pending': True}
    args.output.with_suffix('.pruning-report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'removed_splits'}
                     | {'removed_split_count': len(events)}))


if __name__ == '__main__':
    main()
