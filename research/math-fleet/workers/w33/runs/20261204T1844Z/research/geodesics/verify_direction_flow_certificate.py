"""Replay a weighted direction optimum using only an explicit feasible flow.

No optimizer is imported or called. A feasible flow bounds every
independent-set objective from above; the supplied independent set
attains that bound. Link graphs are rebuilt by transverse projection.
"""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parent


def verify(n, edges, result):
    edges = {tuple(sorted(e)) for e in edges}
    i = result['direction']
    bit = 1 << i
    sites = [v for v in range(1 << n) if not v & bit]
    index = {v: k for k, v in enumerate(sites)}
    transverse = Counter()
    outside_deg = Counter()
    for a, b in edges:
        if a ^ b == bit:
            continue
        assert (a ^ b).bit_count() == 1
        outside_deg[a] += 1
        outside_deg[b] += 1
        transverse[tuple(sorted((a & ~bit, b & ~bit)))] += 1
    links = {e for e, count in transverse.items() if count == 2}
    assert all(count <= 2 for count in transverse.values())
    weights = {v: outside_deg[v]+outside_deg[v|bit]+1 for v in sites}
    B = sum(weights.values())+1
    assert B == result['B'] and result['tie_scale'] == 1
    gain = {v: B-weights[v] for v in sites}
    total_gain = sum(gain.values())
    source, sink = len(sites), len(sites)+1
    caps = {}
    for v in sites:
        if v.bit_count() % 2 == 0:
            caps[source, index[v]] = gain[v]
        else:
            caps[index[v], sink] = gain[v]
    for a, b in links:
        if a.bit_count() % 2:
            a, b = b, a
        assert b.bit_count() % 2
        caps[index[a], index[b]] = total_gain+1
    balance = [0] * (len(sites)+2)
    seen = set()
    for a, b, stated_capacity, amount in result['flow_certificate']:
        assert (a, b) not in seen
        seen.add((a, b))
        assert caps[a, b] == stated_capacity
        assert 0 < amount <= stated_capacity
        balance[a] -= amount
        balance[b] += amount
    flow = result['flow_value']
    assert balance[source] == -flow and balance[sink] == flow
    assert all(balance[v] == 0 for v in range(len(sites)))
    chosen = set(result['chosen_sites'])
    assert chosen <= set(sites)
    assert all(not (a in chosen and b in chosen) for a, b in links)
    assert sum(gain[v] for v in chosen) == total_gain-flow
    assert len(chosen) == result['maximum_cardinality']
    assert sum(weights[v] for v in chosen) == result['minimum_weight']
    current = {v for v in sites if (v, v|bit) in edges}
    assert len(current) == result['current_cardinality']
    assert sum(weights[v] for v in current) == result['current_weight']
    return {'direction': i, 'feasible_flow_value': flow,
            'maximum_cardinality': len(chosen),
            'minimum_added_weight': result['minimum_weight']}


if __name__ == '__main__':
    start = time.monotonic()
    path = ROOT/'direction-multistart-search.json'
    data = json.loads(path.read_text())
    count = 0
    for record in data['records']:
        for result in record['direction_certificates']:
            verify(record['n'], record['edges'], result)
            assert result['maximum_cardinality'] == result['current_cardinality']
            assert result['minimum_weight'] == result['current_weight']
            count += 1
    receipt = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'Independent feasible-flow replay of the bounded-search directional normal forms; no optimizer rerun.',
               'terminal_graphs': len(data['records']), 'direction_certificates': count,
               'seconds': time.monotonic()-start,
               'input_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/'direction-multistart-independent-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))
