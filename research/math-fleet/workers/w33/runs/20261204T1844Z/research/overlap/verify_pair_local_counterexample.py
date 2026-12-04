"""Independent exact adjacent-two-star checker; no search module is imported.

It enumerates each of the 192 ambient adjacent pairs and all 2^11 choices
for the edges incident to at least one endpoint. Every potentially affected
coordinate square is inspected directly. Assertions also compare the local
test with the full 240-square test for every candidate.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import platform

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / 'pair-variance-positive-D.json'
raw = INPUT.read_bytes()
data = json.loads(raw)
n = data['summary']['n']
assert n == 6
N = 1 << n
ambient = [(v, v ^ (1 << i)) for v in range(N) for i in range(n)
           if not (v >> i) & 1]
index = {edge: i for i, edge in enumerate(ambient)}
assert len(ambient) == 192
listed = [tuple(edge) for edge in data['edges']]
assert len(listed) == len(set(listed)) == 126
assert all(edge in index for edge in listed)
E = sum(1 << index[edge] for edge in listed)

squares = []
sqcounts = Counter()
for i, j in combinations(range(n), 2):
    for x in range(N):
        if x & ((1 << i) | (1 << j)):
            continue
        a, b, c, d = x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)
        es = [(a, b), (a, c), (b, d), (c, d)]
        S = sum(1 << index[tuple(sorted(e))] for e in es)
        squares.append(S)
        kept = [e for e in es if E & (1 << index[tuple(sorted(e))])]
        assert len(kept) < 4
        if len(kept) == 2 and len({v for e in kept for v in e}) == 4:
            sqcounts['opposite_two'] += 1
        else:
            sqcounts[str(len(kept))] += 1
assert len(squares) == len(set(squares)) == 240
D = sqcounts['0'] - sqcounts['opposite_two']
assert D == 1
deg = [sum(v in edge for edge in listed) for v in range(N)]
assert Counter(deg) == {4: 28, 3: 19, 5: 15, 6: 1, 2: 1}
assert sum(d*d for d in deg) == 2*n*len(listed)-2*len(squares)+2*D

records = []
legal_total = 0
for u, v in ambient:
    variable_indices = [i for i, edge in enumerate(ambient) if u in edge or v in edge]
    assert len(variable_indices) == 11
    variable = sum(1 << i for i in variable_indices)
    outside = E & ~variable
    affected = [S for S in squares if S & variable]
    assert len(affected) == 25
    legal = 0
    maximum_edges = -1
    maximum_energy_at_equal_edges = -1
    candidate = outside
    old_gray = 0
    for mask in range(1 << len(variable_indices)):
        gray = mask ^ (mask >> 1)
        change = gray ^ old_gray
        if change:
            candidate ^= 1 << variable_indices[change.bit_length() - 1]
        old_gray = gray
        local_ok = all(candidate & S != S for S in affected)
        # Unaffected squares equal their original, already valid state.
        full_ok = all(candidate & S != S for S in squares)
        assert local_ok == full_ok
        if not local_ok:
            continue
        legal += 1
        size = candidate.bit_count()
        maximum_edges = max(maximum_edges, size)
        assert size <= len(listed), (u, v, gray, size)
        if size == len(listed):
            changed_indices = [i for i in variable_indices if (candidate ^ E) & (1 << i)]
            new_deg = deg.copy()
            for i in changed_indices:
                delta = 1 if candidate & (1 << i) else -1
                for x in ambient[i]:
                    new_deg[x] += delta
            energy = sum(d*d for d in new_deg)
            maximum_energy_at_equal_edges = max(maximum_energy_at_equal_edges, energy)
            assert energy <= sum(d*d for d in deg), (u, v, gray, energy)
    assert maximum_edges == 126
    legal_total += legal
    records.append({'pair': [u, v], 'legal_replacements': legal,
                    'maximum_edges': maximum_edges,
                    'maximum_squared_degree_sum_at_126_edges': maximum_energy_at_equal_edges})

receipt = {
    'verified_at_utc': datetime.now(timezone.utc).isoformat(),
    'command': 'python3 w33-research/overlap/verify_pair_local_counterexample.py',
    'python_version': platform.python_version(),
    'input_file': INPUT.name, 'input_sha256': sha256(raw).hexdigest(),
    'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
    'n': n, 'vertices': N, 'edges': len(listed), 'ambient_edges': len(ambient),
    'density_exact': '21/32', 'D': D, 'square_counts': dict(sqcounts),
    'degree_histogram': dict(Counter(deg)), 'squared_degree_sum': sum(d*d for d in deg),
    'adjacent_pairs_checked': len(ambient),
    'replacements_checked': len(ambient)*(1 << 11),
    'square_free_replacements': legal_total,
    'local_square_predicate_equals_full_square_predicate': True,
    'every_legal_replacement_has_at_most_126_edges': True,
    'every_equal_size_legal_replacement_has_no_larger_squared_degree_sum': True,
    'minimum_variance_claim': False,
    'global_optimum_claim': False,
    'full_erdos86_proof_claim': False,
    'per_pair': records,
    'exit_status': 0,
}
(ROOT / 'pair-local-verification-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k != 'per_pair'}, indent=2))
