"""Direct standard-library check of edge optimality under ANY two-star move.

For every unordered pair of cube vertices, inspect every replacement of the
incident edges with greater cardinality than the old incident edge set.
Every candidate is checked against the entire list of 240 coordinate squares.
Replacements with no more incident edges cannot improve total edge count.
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
assert data['summary']['n'] == 6
n = 6
N = 64
ambient = [(x, x ^ (1 << i)) for x in range(N) for i in range(n)
           if not x & (1 << i)]
index = {e: k for k, e in enumerate(ambient)}
listed = [tuple(e) for e in data['edges']]
assert len(listed) == len(set(listed)) == 126
assert all(e in index for e in listed)
E = sum(1 << index[e] for e in listed)
squares = []
square_counts = Counter()
for i, j in combinations(range(n), 2):
    for x in range(N):
        if x & ((1 << i) | (1 << j)):
            continue
        a, b, c, d = x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)
        es = [(a,b), (a,c), (b,d), (c,d)]
        S = sum(1 << index[tuple(sorted(e))] for e in es)
        squares.append(S)
        kept = [e for e in es if E & (1 << index[tuple(sorted(e))])]
        assert len(kept) < 4
        key = 'opposite_two' if len(kept) == 2 and len({v for e in kept for v in e}) == 4 else str(len(kept))
        square_counts[key] += 1
assert len(squares) == len(set(squares)) == 240
assert square_counts['0'] - square_counts['opposite_two'] == 1

records = []
distance_counts = Counter()
candidate_counts = Counter()
for u, v in combinations(range(N), 2):
    distance = (u ^ v).bit_count()
    variable_indices = [k for k,e in enumerate(ambient) if u in e or v in e]
    assert len(variable_indices) == 12 - (distance == 1)
    variable = sum(1 << k for k in variable_indices)
    outside = E & ~variable
    old_count = (E & variable).bit_count()
    checked = 0
    for size in range(old_count + 1, len(variable_indices) + 1):
        for take in combinations(variable_indices, size):
            candidate = outside | sum(1 << k for k in take)
            assert candidate.bit_count() > 126
            checked += 1
            assert any(candidate & S == S for S in squares), (u, v, take)
    distance_counts[distance] += 1
    candidate_counts[distance] += checked
    records.append({'pair': [u,v], 'hamming_distance': distance,
                    'higher_edge_count_replacements_checked': checked})
assert len(records) == 2016
assert distance_counts == {1:192, 2:480, 3:640, 4:480, 5:192, 6:32}
receipt = {
    'verified_at_utc': datetime.now(timezone.utc).isoformat(),
    'command': 'python3 w33-research/overlap/verify_any_pair_local_counterexample.py',
    'python_version': platform.python_version(),
    'input_file': INPUT.name, 'input_sha256': sha256(raw).hexdigest(),
    'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
    'vertices': 64, 'edges': 126, 'D': 1, 'square_counts': dict(square_counts),
    'unordered_vertex_pairs_checked': 2016,
    'pair_counts_by_hamming_distance': dict(distance_counts),
    'higher_edge_count_candidates_by_distance': dict(candidate_counts),
    'total_higher_edge_count_candidates_checked': sum(candidate_counts.values()),
    'each_higher_edge_count_candidate_contains_a_coordinate_square': True,
    'all_equal_or_lower_edge_count_replacements_need_no_square_test': True,
    'minimum_variance_claim': False,
    'global_optimum_claim': False,
    'full_erdos86_proof_claim': False,
    'per_pair': records,
    'exit_status': 0,
}
(ROOT/'any-pair-local-verification-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k != 'per_pair'}, indent=2))
