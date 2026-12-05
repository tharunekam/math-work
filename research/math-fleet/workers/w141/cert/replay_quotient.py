"""Independently audit the numerical graph certificate, including completeness of every split."""
import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def forbidden_path(graph, root, target):
    # Enumerate simple prefixes; the last edge is inspected without extending the path.
    stack = [(root, (root,))]
    while stack:
        tip, path = stack.pop()
        if len(path) in (3, 7) and target in graph[tip] and target not in path:
            return True
        if len(path) < 7:
            for v in graph[tip]:
                if v != target and v not in path:
                    stack.append((v, path + (v,)))
    return False


def edge(graph, a, b):
    graph[a].add(b)
    graph[b].add(a)


def decode(rows, limit):
    n = len(rows)
    require(1 <= n <= limit, 'invalid order')
    require(all(0 <= row < (1 << n) for row in rows), 'edge endpoint out of range')
    graph = [{j for j in range(n) if bit & (1 << j)} for bit in rows]
    require(all(i not in g and len(g) <= 4 for i, g in enumerate(graph)), 'invalid degree or loop')
    require(all(i in graph[j] for i, g in enumerate(graph) for j in g), 'asymmetric edge')
    return graph


def replay(packet):
    data = json.loads(packet.read_text())
    limit, nodes = data['bound'], data['nodes']
    require(limit == 20 and nodes[0]['rows'] == [0], 'wrong origin or bound')
    graphs = [decode(row['rows'], limit) for row in nodes]
    seen, counts = set(), Counter()
    frontier = [0]
    while frontier:
        nid = frontier.pop()
        if nid in seen:
            continue
        seen.add(nid)
        node, g = nodes[nid], graphs[nid]
        i, n = node['pivot'], len(g)
        require(0 <= i < n and len(g[i]) < 4, (nid, 'pivot'))
        # Every genuine old neighbor missing from the state must be in allowed.
        allowed = [j for j in range(n) if j != i and j not in g[i] and len(g[j]) < 4
                   and not forbidden_path(g, i, j)]
        missing = 4 - len(g[i])
        options = {p for t in range(missing + 1) if n + missing - t <= limit
                   for p in itertools.combinations(allowed, t)}
        if node['shortage']:
            require(not options and not node['extensions'], (nid, 'false shortage'))
            counts['shortages'] += 1
        extensions = node['extensions']
        require(len(extensions) == len(options) and {tuple(row[0]) for row in extensions} == options,
                (nid, 'not an exhaustive disjoint split'))
        for choice in extensions:
            old, child = choice[:2]
            ext = [s.copy() for s in g]
            for j in old:
                if forbidden_path(ext, i, j):
                    require(child is None and len(choice) == 2, (nid, old, 'missed forbidden cycle'))
                    counts['cycle_leaves'] += 1
                    break
                edge(ext, i, j)
            else:
                require(child is not None and 0 <= child < len(nodes), (nid, old, 'missing child'))
                for _ in range(missing - len(old)):
                    ext.append(set())
                    edge(ext, i, len(ext)-1)
                require(sum(map(len, ext)) > sum(map(len, g)), (nid, 'no growth'))
                names = choice[2] if choice[2] is not None else list(range(len(ext)))
                target = graphs[child]
                require(len(target) == len(ext) and sorted(names) == list(range(len(ext))), 'bad permutation')
                require(all({names[j] for j in row} == ext[names[a]] for a,row in enumerate(target)),
                        (nid, old, 'edge transfer'))
                counts['realized_transitions'] += 1
                counts['permuted_transitions'] += int(choice[2] is not None)
                frontier.append(child)
    require(len(seen) == len(nodes), 'unreachable certificate nodes')
    return {'sha256':hashlib.sha256(packet.read_bytes()).hexdigest(), 'bytes':packet.stat().st_size,
            'root':[0], 'max_order':limit, 'reachable_states':len(seen), **counts,
            'scope':'Independent finite replay. The Lean checker is separate.'}

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('packet', type=Path)
    args = p.parse_args()
    print(json.dumps(replay(args.packet), indent=2))
