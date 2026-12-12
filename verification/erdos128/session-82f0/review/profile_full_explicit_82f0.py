"""Static workload/partition evidence, without generating or accepting Lean.

Session sess-20261211-2255-82f0. The proxy only balances structurally similar
kernel work; it is not a prediction of elapsed time or a proof acceptance.
"""
from pathlib import Path
from fractions import Fraction
from math import lcm
import hashlib
import json

HERE = Path(__file__).resolve().parent
OWNED = HERE.parent
PACKET_SHA = '41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'


def main():
    raw = (OWNED / 'search/full-2-5/full-2-5-compressed.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PACKET_SHA
    packet = json.loads(raw)
    assert packet['alpha'] == '2/5' and packet['orientation'] == []
    leaves = []

    def walk(node, depth):
        if node[0] == 'b':
            walk(node[3], depth + 1)
            walk(node[4], depth + 1)
            return
        assert node[0] == 'q'
        products, halves, squares = node[1]
        weights = [Fraction(value) for _, _, value in products]
        weights += [Fraction(value) for _, _, value, _, _ in halves]
        weights += [Fraction(value) for _, value in squares]
        den = lcm(*(value.denominator for value in weights))
        dual_terms = sum(len(lo) + len(hi) for _, _, _, lo, hi in halves)
        integer_bits = sum(abs(int(value * den)).bit_length() for value in weights)
        # Fixed 169 residual entries; finite-list lookup cost grows with table
        # length and position. This deliberately transparent integer proxy has
        # no time units and is used only for a reproducible balanced assignment.
        product_work = sum(1 + i + j for i, j, _ in products)
        matrix_work = 169 * (product_work + 26 * len(squares) + 39 * len(halves))
        capacity_work = 13 * (21 + depth) * dual_terms
        proxy = matrix_work + capacity_work + integer_bits
        leaves.append({'leaf_id': len(leaves), 'depth': depth, 'rows': 21 + depth,
                       'products': len(products), 'halves': len(halves),
                       'squares': len(squares), 'dual_terms': dual_terms,
                       'common_denominator_digits': len(str(den)),
                       'encoded_integer_weight_bits': integer_bits,
                       'structural_cost_proxy': proxy})

    walk(packet['tree'], 0)
    assert len(leaves) == 1694
    shards = [{'shard': i, 'leaf_ids': [], 'structural_cost_proxy': 0} for i in range(16)]
    for leaf in sorted(leaves, key=lambda item: (-item['structural_cost_proxy'], item['leaf_id'])):
        shard = min(shards, key=lambda item: (item['structural_cost_proxy'], item['shard']))
        shard['leaf_ids'].append(leaf['leaf_id'])
        shard['structural_cost_proxy'] += leaf['structural_cost_proxy']
    for shard in shards:
        shard['leaf_ids'].sort()
    assert sorted(leaf for shard in shards for leaf in shard['leaf_ids']) == list(range(1694))
    totals = {key: sum(leaf[key] for leaf in leaves) for key in
              ('products', 'halves', 'squares', 'dual_terms', 'encoded_integer_weight_bits', 'structural_cost_proxy')}
    result = {'session_id': 'sess-20261211-2255-82f0',
              'kind': 'STATIC_EXPLICIT_LEAF_WORKLOAD_PROFILE_NOT_TIMING',
              'packet_sha256': PACKET_SHA,
              'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'leaf_count': len(leaves), 'leaves': leaves, 'totals': totals,
              'max_depth': max(leaf['depth'] for leaf in leaves),
              'max_denominator_digits': max(leaf['common_denominator_digits'] for leaf in leaves),
              'proposal_16_balanced_shards': shards,
              'proposal_covers_all_leaves_exactly_once': True,
              'workflow_activated': False, 'kernel_elapsed_time_predicted': False,
              'lean_acceptance': False, 'registered_stock_verdict': False}
    output = HERE / 'full-explicit-static-workload.json'
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    costs = [shard['structural_cost_proxy'] for shard in shards]
    print(json.dumps({'leaf_count': len(leaves), 'totals': totals,
                      'denominator_digits_max': result['max_denominator_digits'],
                      'shard_leaf_counts': [len(shard['leaf_ids']) for shard in shards],
                      'max_to_min_proxy_ratio': max(costs) / min(costs),
                      'report_sha256': hashlib.sha256(output.read_bytes()).hexdigest(),
                      'report_bytes': output.stat().st_size}), flush=True)


if __name__ == '__main__':
    main()
