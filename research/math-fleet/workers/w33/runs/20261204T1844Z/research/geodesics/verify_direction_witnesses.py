"""Independent exact replay of full-direction witness optimizations.

Does not import the optimizer. Link graphs are rebuilt by projecting all
fixed transverse edges and counting parallel multiplicities. Maximum
cardinality/minimum weight is certified by an integer flow and cut;
the fixed-cardinality minimum is enumerated from the opposite parity
class. Every exported graph is rebuilt and checked for a C4 directly
using common neighbors.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter, deque
from datetime import datetime, timezone
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parent


class Flow:
    def __init__(self, size):
        self.g = [[] for _ in range(size)]
        self.original = []

    def add(self, a, b, cap):
        k, l = len(self.g[a]), len(self.g[b])
        self.g[a].append([b, cap, l])
        self.g[b].append([a, 0, k])
        self.original.append((a, k, b, cap))

    def solve(self, s, t):
        total = 0
        while True:
            level = [-1] * len(self.g)
            level[s] = 0
            queue = deque([s])
            while queue:
                a = queue.popleft()
                for b, cap, _ in self.g[a]:
                    if cap and level[b] < 0:
                        level[b] = level[a]+1
                        queue.append(b)
            if level[t] < 0:
                break
            pos = [0] * len(self.g)
            def push(a, bound):
                if a == t:
                    return bound
                while pos[a] < len(self.g[a]):
                    e = self.g[a][pos[a]]
                    b, cap, rev = e
                    if cap and level[b] == level[a]+1:
                        amount = push(b, min(bound, cap))
                        if amount:
                            e[1] -= amount
                            self.g[b][rev][1] += amount
                            return amount
                    pos[a] += 1
                return 0
            while True:
                amount = push(s, 10**100)
                if not amount:
                    break
                total += amount
        reach = {s}
        todo = [s]
        while todo:
            a = todo.pop()
            for b, cap, _ in self.g[a]:
                if cap and b not in reach:
                    reach.add(b)
                    todo.append(b)
        balance = [0] * len(self.g)
        cert = []
        cut = 0
        for a, k, b, cap in self.original:
            used = cap-self.g[a][k][1]
            assert 0 <= used <= cap
            balance[a] -= used
            balance[b] += used
            if a in reach and b not in reach:
                cut += cap
            if used:
                cert.append([a, b, cap, used])
        assert cut == total
        assert balance[s] == -total and balance[t] == total
        assert all(balance[v] == 0 for v in range(len(self.g)) if v not in (s, t))
        return total, cut, cert


def graph_check(n, listed):
    edges = {tuple(sorted(e)) for e in listed}
    assert len(edges) == len(listed)
    adj = [set() for _ in range(1 << n)]
    for a, b in edges:
        assert 0 <= a < b < 1 << n and (a ^ b).bit_count() == 1
        adj[a].add(b)
        adj[b].add(a)
    for a, b in combinations(range(1 << n), 2):
        assert len(adj[a] & adj[b]) <= 1
    deg = [len(s) for s in adj]
    E = sum(d*d for d in deg)
    D8 = sum((2*d-n)**2 for d in deg)-(1 << n)*n
    assert D8 % 8 == 0
    return edges, deg, {'edges': len(edges), 'degree_energy': E, 'D': D8//8}


def replay_direction(n, edges, data):
    i = data['direction']
    bit = 1 << i
    sites = [v for v in range(1 << n) if not v & bit]
    node = {v: j for j, v in enumerate(sites)}
    outside = {e for e in edges if e[0] ^ e[1] != bit}
    multiplicity = Counter()
    deg = Counter()
    for a, b in outside:
        deg[a] += 1
        deg[b] += 1
        projected = tuple(sorted((a & ~bit, b & ~bit)))
        assert projected[0] != projected[1]
        multiplicity[projected] += 1
    links = {e for e, multiplicity in multiplicity.items() if multiplicity == 2}
    assert all(m <= 2 for m in multiplicity.values())
    weights = {v: deg[v]+deg[v|bit]+1 for v in sites}
    current = sum((v, v|bit) in edges for v in sites)
    assert current == data['current_direction_edges']

    # Reverse the parity orientation relative to the optimizer.
    left = [v for v in sites if v.bit_count() % 2 == 1]
    right = [v for v in sites if v.bit_count() % 2 == 0]
    C = 2*sum(weights.values())+1
    gains = {v: C-2*weights[v] for v in sites}
    total_gain = sum(gains.values())
    s, t = len(sites), len(sites)+1
    f = Flow(len(sites)+2)
    for v in left:
        f.add(s, node[v], gains[v])
    for v in right:
        f.add(node[v], t, gains[v])
    for a, b in links:
        if a in right:
            a, b = b, a
        assert a in left and b in right
        f.add(node[a], node[b], total_gain+1)
    flow, cut, flow_certificate = f.solve(s, t)
    alpha = data['maximum_direction_edges']
    minweight = data['minimum_added_weight_at_maximum']
    assert total_gain-flow == C*alpha-2*minweight

    # Independent fixed-count replay: enumerate subsets of the other
    # site parity class, updating forbidden sites by recursion.
    right_pos = {v: j for j, v in enumerate(right)}
    neighbors = []
    for a in left:
        neighbors.append(sum(1 << right_pos[b] for b in right
                             if tuple(sorted((a, b))) in links))
    order = sorted(range(len(right)), key=lambda j: weights[right[j]])
    best = None
    leaves = 0
    def visit(j, count, cost, forbidden):
        nonlocal best, leaves
        if j == len(left):
            leaves += 1
            need = current-count
            if need < 0:
                return
            val = cost
            for k in order:
                if need and not (forbidden >> k) & 1:
                    need -= 1
                    val += weights[right[k]]
            if need == 0 and (best is None or val < best):
                best = val
            return
        visit(j+1, count, cost, forbidden)
        visit(j+1, count+1, cost+weights[left[j]], forbidden | neighbors[j])
    visit(0, 0, 0, 0)
    assert best == data['minimum_added_weight_at_original_count']

    for mode, count, weight in [('maximum_count', alpha, minweight),
                                ('same_count', current, best)]:
        replacement, _, checked = graph_check(n, data[mode+'_edges'])
        assert {e for e in replacement if e[0] ^ e[1] != bit} == outside
        selected = {v for v in sites if (v, v|bit) in replacement}
        assert len(selected) == count
        assert sum(weights[v] for v in selected) == weight
        assert all(not (a in selected and b in selected) for a, b in links)
        assert all(checked[k] == data[mode+'_summary'][k] for k in checked)
    return {'direction': i, 'site_count': len(sites), 'link_count': len(links),
            'cardinality_multiplier': C, 'integer_flow_value': flow,
            'integer_cut_capacity': cut, 'flow_certificate': flow_certificate,
            'reverse_side_fixed_count_subsets': leaves,
            'maximum_direction_edges': alpha,
            'minimum_weight_at_maximum': minweight,
            'minimum_weight_at_original_count': best}


if __name__ == '__main__':
    start = time.monotonic()
    source = ROOT/'direction-witness-checks.json'
    obj = json.loads(source.read_text())
    receipt = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'Independent integer-flow and reverse-enumeration replay; direct C4 checks of every exported graph.',
               'input_sha256': hashlib.sha256(source.read_bytes()).hexdigest(), 'inputs': []}
    for data in obj['inputs']:
        path = ROOT.parent/data['source']
        assert hashlib.sha256(path.read_bytes()).hexdigest() == data['source_sha256']
        raw = json.loads(path.read_text())
        n = raw['summary']['n']
        edges, _, checked = graph_check(n, raw['edges'])
        assert all(checked[k] == data['original'][k] for k in checked)
        receipt['inputs'].append({'source': data['source'],
                                  'directions': [replay_direction(n, edges, d)
                                                 for d in data['directions']]})
    receipt['seconds'] = time.monotonic()-start
    receipt['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/'direction-witness-independent-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({k: v for k, v in receipt.items() if k != 'inputs'}, indent=2))
    print('Verified', sum(len(d['directions']) for d in receipt['inputs']),
          'directional optima and 24 exported replacement graphs.')
