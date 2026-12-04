"""Exact full-direction optimizations of two fixed Q6 witnesses.

Enumerate one site parity class (2^16 choices). For each choice include
all available opposite sites for maximum cardinality; for a prescribed
cardinality choose the cheapest available opposite sites. This covers
all independent sets without iterating through all 2^32 site subsets.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parent
OVERLAP = ROOT.parent / 'overlap'


def summary(n, edges):
    N = 1 << n
    d = [0] * N
    for a, b in edges:
        assert (a ^ b).bit_count() == 1
        d[a] += 1
        d[b] += 1
    counts = Counter()
    for i, j in combinations(range(n), 2):
        for v in range(N):
            if v & ((1 << i) | (1 << j)):
                continue
            a, b, c, z = v, v ^ (1 << i), v ^ (1 << j), v ^ (1 << i) ^ (1 << j)
            es = [(a, b), (a, c), (b, z), (c, z)]
            hit = [tuple(sorted(e)) in edges for e in es]
            assert sum(hit) < 4
            if hit in ([True, False, False, True], [False, True, True, False]):
                counts['opposite_two'] += 1
            else:
                counts[str(sum(hit))] += 1
    D = counts['0'] - counts['opposite_two']
    E = sum(x*x for x in d)
    assert 2*D == E - 2*n*len(edges) + n*(n-1)*(N//4)
    return {'n': n, 'edges': len(edges), 'degree_energy': E, 'D': D,
            'degrees': dict(sorted(Counter(d).items())), 'faces': dict(counts)}


def optimize(n, edges, i):
    N = 1 << n
    sites = [v for v in range(N) if not (v >> i) & 1]
    A = [v for v in sites if v.bit_count() % 2 == 0]
    B = [v for v in sites if v.bit_count() % 2 == 1]
    bj = {v: j for j, v in enumerate(B)}
    def has(v, w):
        return tuple(sorted((v, w))) in edges
    d = [0] * N
    for a, b in edges:
        d[a] += 1
        d[b] += 1
    weights = {v: d[v]+d[v^(1<<i)]-2*has(v, v^(1<<i))+1 for v in sites}
    neighborhoods = []
    for v in A:
        mask = 0
        for j in range(n):
            if j == i:
                continue
            u = v ^ (1 << j)
            if has(v, u) and has(v^(1<<i), u^(1<<i)):
                mask |= 1 << bj[u]
        neighborhoods.append(mask)
    current = sum(has(v, v^(1<<i)) for v in sites)
    full_b = (1 << len(B))-1
    bsum = [0] * (1 << len(B))
    for mask in range(1, len(bsum)):
        bit = mask & -mask
        bsum[mask] = bsum[mask ^ bit] + weights[B[bit.bit_length()-1]]
    un = [0] * (1 << len(A))
    asum = [0] * len(un)
    best = (-1, 0)
    best_pair = None
    best_fixed = None
    fixed_pair = None
    cheap_b = sorted(range(len(B)), key=lambda j: (weights[B[j]], B[j]))
    for mask in range(len(un)):
        if mask:
            bit = mask & -mask
            j = bit.bit_length()-1
            un[mask] = un[mask ^ bit] | neighborhoods[j]
            asum[mask] = asum[mask ^ bit] + weights[A[j]]
        avail = full_b ^ un[mask]
        card = mask.bit_count() + avail.bit_count()
        weight = asum[mask] + bsum[avail]
        if (card, -weight) > best:
            best = (card, -weight)
            best_pair = (mask, avail)
        needed = current-mask.bit_count()
        if 0 <= needed <= avail.bit_count():
            selected_b = 0
            fixed_weight = asum[mask]
            for j in cheap_b:
                if needed and (avail >> j) & 1:
                    selected_b |= 1 << j
                    fixed_weight += weights[B[j]]
                    needed -= 1
            assert needed == 0
            if best_fixed is None or fixed_weight < best_fixed:
                best_fixed = fixed_weight
                fixed_pair = (mask, selected_b)
    outside = {e for e in edges if e[0] ^ e[1] != 1 << i}
    def build(pair):
        selected = ([v for j, v in enumerate(A) if (pair[0] >> j) & 1]
                    + [v for j, v in enumerate(B) if (pair[1] >> j) & 1])
        return outside | {(v, v^(1<<i)) for v in selected}
    maximum = build(best_pair)
    fixed = build(fixed_pair)
    baseline = [0] * N
    for a, b in outside:
        baseline[a] += 1
        baseline[b] += 1
    base_energy = sum(x*x for x in baseline)
    maximum_summary = summary(n, maximum)
    fixed_summary = summary(n, fixed)
    assert maximum_summary['degree_energy'] == base_energy-2*best[1]
    assert fixed_summary['degree_energy'] == base_energy+2*best_fixed
    assert len(fixed) == len(edges)
    return {'direction': i, 'current_direction_edges': current,
            'maximum_direction_edges': best[0], 'minimum_added_weight_at_maximum': -best[1],
            'minimum_added_weight_at_original_count': best_fixed,
            'one_side_subsets_enumerated': len(un),
            'maximum_count_summary': maximum_summary, 'same_count_summary': fixed_summary,
            'maximum_count_edges': sorted(maximum), 'same_count_edges': sorted(fixed)}


if __name__ == '__main__':
    start = time.monotonic()
    result = {'status': 'PASS', 'checked_at_utc': datetime.now(timezone.utc).isoformat(),
              'scope': 'Exact full-coordinate replacements of two fixed witnesses; no global optimality assertion.',
              'inputs': []}
    for name in ['star-local-positive-D.json', 'pair-variance-positive-D.json']:
        path = OVERLAP/name
        obj = json.loads(path.read_text())
        n = obj['summary']['n']
        edges = {tuple(sorted(e)) for e in obj['edges']}
        data = {'source': str(path.relative_to(ROOT.parent)),
                'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                'original': summary(n, edges), 'directions': []}
        for i in range(n):
            data['directions'].append(optimize(n, edges, i))
        result['inputs'].append(data)
    result['seconds'] = time.monotonic()-start
    result['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/'direction-witness-checks.json').write_text(json.dumps(result, indent=2)+'\n')
    for data in result['inputs']:
        print(data['source'], data['original'], flush=True)
        for d in data['directions']:
            print('direction', d['direction'], 'count', d['current_direction_edges'],
                  'max', d['maximum_direction_edges'],
                  'best_max', {k:d['maximum_count_summary'][k] for k in ['edges','degree_energy','D']},
                  'best_same', {k:d['same_count_summary'][k] for k in ['edges','degree_energy','D']}, flush=True)
    print('seconds', result['seconds'], flush=True)
