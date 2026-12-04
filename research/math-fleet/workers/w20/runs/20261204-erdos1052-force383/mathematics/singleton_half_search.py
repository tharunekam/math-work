"""Replay force383 with a singleton-half leaf bound and exact child enumeration.

Each DFS retains all open paths when a resource or semantic guard is reached.
The optional local policy tests a bounded cheap subtree at an existing pruned
leaf, then retains that original expensive leaf if the cheap subtree stays open.
"""

import argparse
from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json
from math import prod
from pathlib import Path
import sys
import time

from audit_linear_caps import S, bound_product, cd, price, prime_floor, pure

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'certificate'))
import generate_subtrees as g

ROOTS = {
    'no281': ('search_no383_v2.result.json.gz', ((3, 3, 3, 3, 31, 47, 127), 27, 414)),
    'with281': ('search281_cert_v2.result.json.gz', ((3, 3, 3, 31, 127, 281), 28, 681)),
}


def ratio(state):
    tokens, exponent, _ = state
    return 9 * prod(tokens) * g.HUGE * (g.HUGE - 1), (2**exponent) * (g.HUGE + 1)**2


def singleton_half(state, numerator, denominator):
    tokens, _, lower = state
    minimum = min(tokens, default=1)
    weights = [max(price(prime_floor(q, lower)),
                   S + cd(S, max(lower, 2 * q * minimum - 1) - 1)) for q in tokens]
    cap = cd(bound_product(weights) * pure(lower), S)
    return cap * denominator < S * numerator


def children(state, numerator, denominator, stats):
    tokens, exponent, lower = state
    if numerator <= denominator:
        return None, 'need_not_above_one'
    length = len(tokens)
    cutoff = ((2 * length + 4) * denominator) // (numerator - denominator) + 2 * length + 4
    stats.max_cutoff = max(stats.max_cutoff, cutoff)
    if not (cutoff + 1 < 2**60 and cutoff < g.HUGE and 3 < lower):
        return None, 'step_gate'
    if length > 18:
        return None, 'token_enumeration_resource_limit'
    budget = prod(tokens)
    result = []
    for d in dict.fromkeys(g.divisors(tokens)):
        stats.count['divisors_at_branches'] += 1
        for a in range(1, 61):
            r = d * 2**a - 1
            stats.count['dyadic_ticks'] += 1
            if r > cutoff:
                break
            if r < lower:
                continue
            stats.count['interval_candidates'] += 1
            if g.composite(r) or 2**(exponent + a) * d >= 9 * budget * r:
                continue
            rest = g.remove_cost(d, tokens)
            if not (d > 0 and a > 0 and d * prod(rest) == budget and
                    exponent + a <= g.HUGE and all(q in tokens for q in rest)):
                return None, 'choice_validity'
            result.append((r, ((r,) + rest, exponent + a, r + 1)))
    return result, None


@dataclass
class Stats:
    count: Counter = field(default_factory=Counter)
    max_depth: int = 0
    max_cutoff: int = 0
    max_tokens: int = 0
    max_arity: int = 0

    def add(self, other):
        self.count.update(other.count)
        for name in ('max_depth', 'max_cutoff', 'max_tokens', 'max_arity'):
            setattr(self, name, max(getattr(self, name), getattr(other, name)))

    def summary(self):
        return dict(self.count, max_depth=self.max_depth, max_cutoff=self.max_cutoff,
                    max_tokens=self.max_tokens, max_arity=self.max_arity)


def open_record(path, state, reason):
    tokens, v, N = state
    return {'path': path, 'tokens': tokens, 'exponent': v, 'lower': N, 'reason': reason}


def visit(root_state, starting_path, node_limit, depth_limit, records=None,
          local_policy=None, stream=None, expensive_examples=None):
    stack = [(starting_path, root_state)]
    stats = Stats()
    frontier = []
    while stack:
        if stats.count['nodes'] >= node_limit:
            frontier.extend(open_record(path, state, 'node_limit') for path, state in stack)
            break
        path, state = stack.pop()
        tokens, _, _ = state
        rec = records.get(path) if records is not None else None
        if local_policy and rec and rec['kind'] == 'pruned':
            local_ops = bytearray() if stream is not None else None
            scratch, open_paths = visit(state, path, *local_policy, stream=local_ops)
            if not open_paths:
                stats.add(scratch)
                stats.count['original_prunes_closed_locally'] += 1
                if stream is not None:
                    stream.extend(local_ops)
            else:
                stats.count['nodes'] += 1
                stats.count['retained_expensive_leaves'] += 1
                stats.count['discarded_trial_nodes'] += scratch.count['nodes']
                if stream is not None:
                    stream.append(1)
                if expensive_examples is not None:
                    expensive_examples.append({'path': path, 'tokens': tokens, 'exponent': state[1],
                                               'lower': state[2], 'attempted_nodes': scratch.count['nodes']})
            continue
        stats.count['nodes'] += 1
        stats.max_depth = max(stats.max_depth, len(path))
        stats.max_tokens = max(stats.max_tokens, len(tokens))
        if rec is not None:
            stats.count['original_' + rec['kind'] + '_visited'] += 1
            assert rec['N'] == state[2]
            assert Counter(tokens) == Counter(dict(rec['budget']))
        numerator, denominator = ratio(state)
        if singleton_half(state, numerator, denominator):
            stats.count['singleton_leaves'] += 1
            stats.count['singleton_token_visits_at_leaves'] += len(tokens)
            if stream is not None:
                stream.append(0)
            continue
        if len(path) - len(starting_path) >= depth_limit:
            frontier.append(open_record(path, state, 'depth_limit'))
            continue
        kids, reason = children(state, numerator, denominator, stats)
        if reason:
            frontier.append(open_record(path, state, reason))
            continue
        if rec is not None and rec['kind'] in ['branch', 'no_candidates']:
            assert sorted(r for r, _ in kids) == rec['candidates']
        stats.count['branches'] += 1
        stats.count['child_edges'] += len(kids)
        stats.max_arity = max(stats.max_arity, len(kids))
        if not kids:
            stats.count['empty_branches'] += 1
        if stream is not None:
            assert len(kids) + 2 <= 255
            stream.append(2 + len(kids))
        stack.extend((path + (r,), child) for r, child in reversed(kids))
    return stats, frontier


def audit(label, args):
    packet, initial = ROOTS[label]
    _, raw = g.read_compressed_packet(HERE / packet)
    prior = json.loads(raw)
    records = {tuple(rec['path']): rec for rec in prior['records']}
    assert not prior['open'] and len(records) == len(prior['records'])
    assert all(g.composite(2**a - 1) for a in range(2, 61)
               if a not in (2, 3, 5, 7, 13, 17, 19, 31))
    policies = [(None, 'singleton_only')]
    if args.hybrid_only:
        policies = []
    if not args.pure_only:
        policies.extend(((n, depth), 'local_' + str(n) + '_depth_' + str(depth))
                        for n, depth in [(1, 0), (16, 1), (64, 2), (256, 3), (1024, 5)])
    variants = []
    for policy, name in policies:
        start = time.monotonic()
        stream = bytearray()
        expensive = []
        stats, frontier = visit(initial, (), args.node_limit, args.depth_limit, records,
                                policy, stream, expensive)
        full = not frontier
        if full:
            assert stats.count['child_edges'] + 1 == stats.count['nodes']
            assert len(stream) == stats.count['nodes']
        row = {'name': name, 'complete_python_replay': full,
               'elapsed_seconds': time.monotonic() - start, 'statistics': stats.summary(),
               'open_count': len(frontier), 'open_reasons': dict(Counter(x['reason'] for x in frontier)),
               'open_frontier': frontier,
               'expensive_leaf_count': len(expensive),
               'preorder_sha256': hashlib.sha256(stream).hexdigest() if full else None}
        if full and args.write_programs:
            destination = args.output.parent / (label + '-' + name + '.ops')
            destination.write_bytes(stream)
            row['opcode_file'] = str(destination)
        variants.append(row)
        print(json.dumps({'root': label, 'variant': name, 'nodes': stats.count['nodes'],
                          'branches': stats.count['branches'], 'open': len(frontier),
                          'expensive': len(expensive), 'depth': stats.max_depth,
                          'max_cutoff': stats.max_cutoff,'seconds': round(row['elapsed_seconds'], 3)}), flush=True)
    return {'root': label, 'original_nodes': len(records),
            'original_stats': dict(Counter(r['kind'] for r in records.values())),
            'source_tree_sha256': hashlib.sha256(raw).hexdigest(), 'variants': variants}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', choices=ROOTS, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--node-limit', type=int, default=200000)
    parser.add_argument('--depth-limit', type=int, default=100)
    parser.add_argument('--pure-only', action='store_true')
    parser.add_argument('--hybrid-only', action='store_true')
    parser.add_argument('--write-programs', action='store_true')
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    report = audit(args.root, args)
    report.update(arithmetic='exact Python integers', node_limit=args.node_limit,
                  depth_limit=args.depth_limit, official_checked=False)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
