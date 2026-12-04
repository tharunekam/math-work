"""Independently check row-plane parity with modular dynamic programming.

No Pluecker parity formula is used here. Five odd coordinates are enumerated
through their reachable pair of row sums modulo 32.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reachable_odd_zero(a, b, modulus=32):
    states = {(0, 0)}
    counts = []
    for x, y in zip(a, b):
        increments = {(x * t % modulus, y * t % modulus)
                      for t in range(1, modulus, 2)}
        states = {((u + v) % modulus, (s + t) % modulus)
                  for u, s in states for v, t in increments}
        counts.append(len(states))
    return (0, 0) in states, counts


def main():
    source = ROOT / 'strategy/odd_plane_orbits.json'
    records = json.loads(source.read_text())
    results = []
    for item in records:
        a, b = item['first'], item['second']
        assert len(a) == len(b) == 5 and max(map(abs, a + b)) <= 3
        minors = [a[i] * b[j] - a[j] * b[i] for i in range(5) for j in range(i)]
        assert any(minors) and max(map(abs, minors)) <= 18
        feasible, sizes = reachable_odd_zero(a, b)
        assert feasible == item['odd'], item
        results.append({'id': item['id'], 'mod32_odd_solution': feasible,
                        'reachable_states_by_coordinate': sizes})
    feasible_ids = [x['id'] for x in results if x['mod32_odd_solution']]
    assert len(records) == 179 and feasible_ids == [1, 2, 3, 11, 18]
    print(json.dumps({'modulus': 32, 'planes': len(records),
                      'odd_feasible_ids': feasible_ids, 'all_parity_decisions_match': True,
                      'whole_problem_solved': False,
                      'input_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                      'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'results': results}, indent=2))


if __name__ == '__main__':
    main()
