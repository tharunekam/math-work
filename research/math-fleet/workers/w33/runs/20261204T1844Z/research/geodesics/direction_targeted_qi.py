"""Target positive individual directional defect under both normal forms.

The lexicographic objective is (edge count, -degree energy, Q_target).
The tertiary term never sacrifices either primary objective. On a
direction replacement it is an exact linear site weight; on a star it
is evaluated on the n-1 affected target faces. All terminal primary
normal-form claims are independently recertified.
"""
from pathlib import Path
from itertools import combinations
from datetime import datetime, timezone
import hashlib
import json
import random
import time
from direction_flow_search import metrics, edge_set, set_edge, direction_optimum, star_optimum
from verify_direction_witnesses import Flow, graph_check
from verify_direction_flow_certificate import verify

ROOT = Path(__file__).resolve().parent


def face_defect(a, b, c, d):
    if not (a or b or c or d):
        return 1
    if (a and d and not b and not c) or (b and c and not a and not d):
        return -1
    return 0


def qvalue(stars, target):
    n = len(stars).bit_length()-1
    value = 0
    for j in range(n):
        if j == target:
            continue
        for v in range(len(stars)):
            if v & ((1 << target) | (1 << j)):
                continue
            value += face_defect((stars[v] >> target) & 1, (stars[v] >> j) & 1,
                                 (stars[v^(1<<target)] >> j) & 1,
                                 (stars[v^(1<<j)] >> target) & 1)
    return 2*value


def target_direction(stars, direction, target):
    n = len(stars).bit_length()-1
    bit = 1 << direction
    sites = [v for v in range(len(stars)) if not v & bit]
    index = {v: k for k, v in enumerate(sites)}
    w = {v: stars[v].bit_count()+stars[v^bit].bit_count()
         -2*((stars[v] >> direction) & 1)+1 for v in sites}
    B = sum(w.values())+1
    scale = 2*len(sites)+1
    c = {}
    for v in sites:
        if target == direction:
            c[v] = 0
        else:
            a = (stars[v] >> target) & 1
            b = (stars[v^bit] >> target) & 1
            c[v] = 1 if a and b else (-1 if not a and not b else 0)
    gain = {v: (B-w[v])*scale+c[v] for v in sites}
    total_gain = sum(gain.values())
    s, t = len(sites), len(sites)+1
    network = Flow(len(sites)+2)
    for v in sites:
        if v.bit_count() % 2 == 0:
            network.add(s, index[v], gain[v])
        else:
            network.add(index[v], t, gain[v])
    for v in sites:
        if v.bit_count() % 2:
            continue
        for j in range(n):
            if j != direction and (stars[v] >> j) & 1 and (stars[v^bit] >> j) & 1:
                network.add(index[v], index[v^(1<<j)], total_gain+1)
    flow, _, _ = network.solve(s, t)
    reach = {s}
    todo = [s]
    while todo:
        a = todo.pop()
        for b, cap, _ in network.g[a]:
            if cap and b not in reach:
                reach.add(b)
                todo.append(b)
    chosen = {v for v in sites if (index[v] in reach) == (v.bit_count() % 2 == 0)}
    assert sum(gain[v] for v in chosen) == total_gain-flow
    current = {v for v in sites if (stars[v] >> direction) & 1}
    before = (len(current), -sum(w[v] for v in current), sum(c[v] for v in current))
    after = (len(chosen), -sum(w[v] for v in chosen), sum(c[v] for v in chosen))
    assert after >= before
    return chosen, before, after


def target_star(stars, v, target):
    n = len(stars).bit_length()-1
    old = stars[v]
    conflict = [0] * n
    for i, j in combinations(range(n), 2):
        if (stars[v^(1<<i)] >> j) & 1 and (stars[v^(1<<j)] >> i) & 1:
            conflict[i] |= 1 << j
            conflict[j] |= 1 << i
    w = [2*(stars[v^(1<<i)].bit_count()-((old >> i) & 1))+1 for i in range(n)]
    def local(mask):
        return sum(face_defect((mask >> target) & 1, (mask >> j) & 1,
                              (stars[v^(1<<target)] >> j) & 1,
                              (stars[v^(1<<j)] >> target) & 1)
                   for j in range(n) if j != target)
    legal = [False] * (1 << n)
    costs = [0] * (1 << n)
    legal[0] = True
    best = (0, 0, local(0))
    take = 0
    for mask in range(1, 1 << n):
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        if legal[rest] and not conflict[i] & rest:
            legal[mask] = True
            costs[mask] = costs[rest]+w[i]
            score = (mask.bit_count(), -costs[mask], local(mask))
            if score > best:
                best, take = score, mask
    current = (old.bit_count(), -sum(w[i] for i in range(n) if (old >> i) & 1), local(old))
    assert best >= current
    return take, current, best


def normalize_target(n, edges, target, seed):
    rng = random.Random(seed)
    stars = [0] * (1 << n)
    for a, b in edges:
        stars[a] |= a ^ b
        stars[b] |= a ^ b
    initial = metrics(stars)
    initial_q = qvalue(stars, target)
    steps = []
    sweeps = 0
    while True:
        changed = False
        directions = list(range(n))
        rng.shuffle(directions)
        for j in directions:
            chosen, before_local, after_local = target_direction(stars, j, target)
            if after_local == before_local:
                continue
            old = metrics(stars)
            oldq = qvalue(stars, target)
            for v in range(1 << n):
                if not (v >> j) & 1:
                    set_edge(stars, v, j, v in chosen)
            new = metrics(stars)
            newq = qvalue(stars, target)
            assert (new['edges'], -new['degree_energy']) >= (old['edges'], -old['degree_energy'])
            assert (new['edges'], -new['degree_energy'], newq) > (old['edges'], -old['degree_energy'], oldq)
            if j != target:
                assert newq-oldq == 2*(after_local[2]-before_local[2])
            elif before_local[:2] == after_local[:2]:
                assert newq == oldq
            steps.append(['direction', j, new['edges'], new['degree_energy'], newq])
            changed = True
        vertices = list(range(1 << n))
        rng.shuffle(vertices)
        for v in vertices:
            take, before_local, after_local = target_star(stars, v, target)
            if before_local == after_local:
                continue
            old = metrics(stars)
            oldq = qvalue(stars, target)
            for j in range(n):
                set_edge(stars, v, j, bool((take >> j) & 1))
            new = metrics(stars)
            newq = qvalue(stars, target)
            assert (new['edges'], -new['degree_energy']) >= (old['edges'], -old['degree_energy'])
            assert (new['edges'], -new['degree_energy'], newq) > (old['edges'], -old['degree_energy'], oldq)
            assert newq-oldq == 2*(after_local[2]-before_local[2])
            steps.append(['star', v, new['edges'], new['degree_energy'], newq])
            changed = True
        sweeps += 1
        assert sweeps < 1000
        if not changed:
            break
    final_edges = sorted(edge_set(stars))
    graph_check(n, final_edges)
    certs = [direction_optimum(stars, i, include_flow=True) for i in range(n)]
    for c in certs:
        verify(n, final_edges, c)
        assert c['current_cardinality'] == c['maximum_cardinality']
        assert c['current_weight'] == c['minimum_weight']
    for v in range(1 << n):
        best, current = star_optimum(stars, v)
        assert best[:2] == current
    qs = [qvalue(stars, i) for i in range(n)]
    assert sum(qs) == 4*metrics(stars)['D']
    return {'summary': metrics(stars), 'edges': final_edges, 'target': target,
            'initial': initial, 'initial_target_Q': initial_q, 'final_target_Q': qs[target],
            'directional_terms': qs, 'sweeps': sweeps, 'steps': steps,
            'all_directions_lex_optimal': True, 'all_stars_lex_optimal': True,
            'direction_certificates': certs}


if __name__ == '__main__':
    start = time.monotonic()
    tasks = []
    raw = json.loads((ROOT/'direction-normalized-126.json').read_text())
    tasks.append(('normalized126_target3', 6, raw['edges'], 3))
    pool = []
    for name in ['direction-multistart-search.json', 'direction-large-search.json']:
        data = json.loads((ROOT/name).read_text())
        pool.extend(r for r in data['records'] if r['all_stars_lex_optimal'])
    for n in [5, 6, 7, 8]:
        seen = set()
        selected = []
        for r in sorted((r for r in pool if r['summary']['n'] == n),
                        key=lambda r: (-r['summary']['D'], -r['summary']['edges'])):
            key = tuple(tuple(e) for e in r['edges'])
            if key not in seen:
                seen.add(key)
                selected.append(r)
            if len(selected) == 3:
                break
        for j, r in enumerate(selected):
            for target in range(n):
                tasks.append((f'q{n}_start{j}_target{target}', n, r['edges'], target))
    records = []
    for k, (name, n, edges, target) in enumerate(tasks):
        result = normalize_target(n, edges, target, 7654000+k)
        result['task_name'] = name
        records.append(result)
        if result['final_target_Q'] > 0 or result['summary']['D'] > 0:
            path = ROOT/('targeted-'+name+'.json')
            path.write_text(json.dumps(result, indent=2)+'\n')
            print('POSITIVE', path.name, result['summary'], result['directional_terms'], flush=True)
        if k == 0 or (k+1) % 15 == 0:
            print('PROGRESS', k+1, 'of', len(tasks), name, result['summary'], result['final_target_Q'], flush=True)
    receipt = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
               'scope': 'Fixed tertiary-target search; no exhaustive or asymptotic exclusion.',
               'seconds': time.monotonic()-start,
               'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'tasks': len(tasks), 'records': records}
    (ROOT/'direction-targeted-qi-search.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print('COMPLETED', len(tasks), 'tasks;', receipt['seconds'], 'seconds;',
          'max_target', max(r['final_target_Q'] for r in records), flush=True)
