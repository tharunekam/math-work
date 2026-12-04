"""Bounded search for positive defect under coordinate and star lex optima.

The exact direction optimizer is weighted bipartite min-cut. Every
reported terminal graph is directly checked and every direction has a
flow certificate of its objective. A positive witness is independently
replayed using exhaustive one-side enumeration in a separate step.
Unsuccessful searches prove no universal statement.
"""
from pathlib import Path
from itertools import combinations
from datetime import datetime, timezone
import hashlib
import json
import random
import time
from verify_direction_witnesses import Flow, graph_check

ROOT = Path(__file__).resolve().parent


def edge_set(stars):
    n = len(stars).bit_length()-1
    return {(v, v^(1<<i)) for v in range(len(stars)) for i in range(n)
            if not (v >> i) & 1 and (stars[v] >> i) & 1}


def set_edge(stars, v, i, yes):
    bit = 1 << i
    u = v ^ bit
    if yes:
        stars[v] |= bit
        stars[u] |= bit
    else:
        stars[v] &= ~bit
        stars[u] &= ~bit


def metrics(stars):
    n = len(stars).bit_length()-1
    ds = [s.bit_count() for s in stars]
    m = sum(ds)//2
    E = sum(d*d for d in ds)
    D8 = sum((2*d-n)**2 for d in ds)-len(stars)*n
    assert D8 % 8 == 0
    return {'n': n, 'edges': m, 'degree_energy': E, 'D': D8//8}


def direction_optimum(stars, i, rng=None, include_flow=False):
    n = len(stars).bit_length()-1
    sites = [v for v in range(len(stars)) if not (v >> i) & 1]
    index = {v: k for k, v in enumerate(sites)}
    bit = 1 << i
    left = [v for v in sites if v.bit_count() % 2 == 0]
    right = [v for v in sites if v.bit_count() % 2 == 1]
    weights = {v: stars[v].bit_count()+stars[v^bit].bit_count()
               -2*((stars[v] >> i) & 1)+1 for v in sites}
    B = sum(weights.values())+1
    if rng is None:
        scale = 1
        bonus = {v: 0 for v in sites}
    else:
        scale = 31*len(sites)+1
        bonus = {v: rng.randrange(32) for v in sites}
    capacities = {v: (B-weights[v])*scale+bonus[v] for v in sites}
    total = sum(capacities.values())
    source, sink = len(sites), len(sites)+1
    network = Flow(len(sites)+2)
    for v in left:
        network.add(source, index[v], capacities[v])
    for v in right:
        network.add(index[v], sink, capacities[v])
    links = []
    for v in left:
        for j in range(n):
            if j == i:
                continue
            u = v ^ (1 << j)
            if (stars[v] >> j) & 1 and (stars[v^bit] >> j) & 1:
                links.append((v, u))
                network.add(index[v], index[u], total+1)
    flow, cut, certificate = network.solve(source, sink)
    reach = {source}
    todo = [source]
    while todo:
        v = todo.pop()
        for u, cap, _ in network.g[v]:
            if cap and u not in reach:
                reach.add(u)
                todo.append(u)
    chosen = ({v for v in left if index[v] in reach}
              | {v for v in right if index[v] not in reach})
    assert all(not (a in chosen and b in chosen) for a, b in links)
    assert sum(capacities[v] for v in chosen) == total-flow
    card = len(chosen)
    weight = sum(weights[v] for v in chosen)
    current = {v for v in sites if (stars[v] >> i) & 1}
    result = {'direction': i, 'current_cardinality': len(current),
              'maximum_cardinality': card,
              'current_weight': sum(weights[v] for v in current),
              'minimum_weight': weight, 'B': B, 'tie_scale': scale,
              'flow_value': flow, 'cut_capacity': cut,
              'chosen_sites': sorted(chosen)}
    if include_flow:
        result['flow_certificate'] = certificate
    return result


def star_optimum(stars, v):
    n = len(stars).bit_length()-1
    old = stars[v]
    conflict = [0] * n
    for i, j in combinations(range(n), 2):
        if (stars[v^(1<<i)] >> j) & 1 and (stars[v^(1<<j)] >> i) & 1:
            conflict[i] |= 1 << j
            conflict[j] |= 1 << i
    weights = [2*(stars[v^(1<<i)].bit_count()-((old >> i) & 1))+1 for i in range(n)]
    legal = [False] * (1 << n)
    value = [0] * (1 << n)
    legal[0] = True
    best = (0, 0, 0)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        if legal[rest] and not conflict[i] & rest:
            legal[mask] = True
            value[mask] = value[rest]+weights[i]
            if (mask.bit_count(), -value[mask]) > best[:2]:
                best = (mask.bit_count(), -value[mask], mask)
    current = (old.bit_count(), -sum(weights[i] for i in range(n) if (old >> i) & 1))
    return best, current


def greedy(n, rng):
    stars = [0] * (1 << n)
    available = [(v, i) for v in range(1 << n) for i in range(n) if not (v >> i) & 1]
    rng.shuffle(available)
    for v, i in available:
        u = v ^ (1 << i)
        if all(not ((stars[v] >> j) & 1 and (stars[u] >> j) & 1
                    and (stars[v^(1<<j)] >> i) & 1) for j in range(n) if j != i):
            set_edge(stars, v, i, True)
    return stars


def normalize(stars, rng, with_stars):
    n = len(stars).bit_length()-1
    steps = 0
    sweeps = 0
    while True:
        changed = False
        order = list(range(n))
        rng.shuffle(order)
        for i in order:
            result = direction_optimum(stars, i, rng)
            if (result['maximum_cardinality'], -result['minimum_weight']) > (
                    result['current_cardinality'], -result['current_weight']):
                before = metrics(stars)
                chosen = set(result['chosen_sites'])
                for v in range(len(stars)):
                    if not (v >> i) & 1:
                        set_edge(stars, v, i, v in chosen)
                after = metrics(stars)
                assert (after['edges'], -after['degree_energy']) > (before['edges'], -before['degree_energy'])
                changed = True
                steps += 1
        if with_stars:
            vertices = list(range(len(stars)))
            rng.shuffle(vertices)
            for v in vertices:
                best, current = star_optimum(stars, v)
                if best[:2] > current:
                    before = metrics(stars)
                    for i in range(n):
                        set_edge(stars, v, i, bool((best[2] >> i) & 1))
                    after = metrics(stars)
                    assert (after['edges'], -after['degree_energy']) > (before['edges'], -before['degree_energy'])
                    changed = True
                    steps += 1
        sweeps += 1
        if not changed:
            break
        assert sweeps < 1000
    checked_edges, _, direct = graph_check(n, sorted(edge_set(stars)))
    assert direct == {k: metrics(stars)[k] for k in direct}
    directions = [direction_optimum(stars, i, include_flow=True) for i in range(n)]
    assert all((d['maximum_cardinality'], -d['minimum_weight']) ==
               (d['current_cardinality'], -d['current_weight']) for d in directions)
    star_improvements = []
    for v in range(len(stars)):
        best, current = star_optimum(stars, v)
        if best[:2] > current:
            star_improvements.append({'vertex': v, 'best': list(best), 'current': list(current)})
    if with_stars:
        assert not star_improvements
    return {'summary': metrics(stars), 'edges': sorted(checked_edges),
            'sweeps': sweeps, 'accepted_changes': steps,
            'all_directions_lex_optimal': True,
            'all_stars_lex_optimal': not star_improvements,
            'star_improvements': star_improvements,
            'direction_certificates': directions}


if __name__ == '__main__':
    start = time.monotonic()
    records = []
    witness_count = 0
    for n, starts in [(5, 24), (6, 40)]:
        for seed in range(starts):
            rng = random.Random(100000*n+seed)
            stars = greedy(n, rng)
            first = normalize(stars, rng, False)
            first.update({'n': n, 'seed': seed, 'mode': 'directions'})
            records.append(first)
            if first['summary']['D'] > 0:
                witness_count += 1
                name = f'direction-positive-D-q{n}-seed{seed}.json'
                (ROOT/name).write_text(json.dumps(first, indent=2)+'\n')
                print('POSITIVE', name, first['summary'], first['all_stars_lex_optimal'], flush=True)
            second = normalize(stars, rng, True)
            second.update({'n': n, 'seed': seed, 'mode': 'directions_and_stars'})
            records.append(second)
            if second['summary']['D'] > 0:
                witness_count += 1
                name = f'direction-star-positive-D-q{n}-seed{seed}.json'
                (ROOT/name).write_text(json.dumps(second, indent=2)+'\n')
                print('POSITIVE', name, second['summary'], flush=True)
        subset = [r for r in records if r['n'] == n]
        print('DIMENSION', n, 'starts', starts, 'maxD', max(r['summary']['D'] for r in subset),
              'maxEdges', max(r['summary']['edges'] for r in subset), flush=True)
    receipt = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'Bounded 24-start Q5 and 40-start Q6 search; unsuccessful outcomes are not universal exclusions.',
               'seconds': time.monotonic()-start, 'positive_records': witness_count,
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'records': records}
    (ROOT/'direction-multistart-search.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print('COMPLETED', len(records), 'terminal graphs;', witness_count, 'positive records;', receipt['seconds'], 'seconds', flush=True)
