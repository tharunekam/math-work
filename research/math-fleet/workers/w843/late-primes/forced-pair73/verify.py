"""Replay both certificates in integer arithmetic; check all listed CRT witnesses."""
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OLD = tuple(p for p in range(2, 72) if all(p % d for d in range(2, p)))
FULL = OLD + (73,)
RESULT = json.loads((ROOT / 'validation.json').read_text())


def replay(name, length, primes, parities, excluded=()):
    source = (ROOT / (name + '.json')).read_bytes()
    data = json.loads(source)
    expected = RESULT['certificates'][name]
    assert len(source) == expected['bytes'] and sha256(source).hexdigest() == expected['digest']
    assert data['length'] == length and tuple(data['primes']) == primes
    assert tuple(map(tuple, data.get('excluded_residues', []))) == excluded
    stats = {'leaves': 0, 'splits': 0, 'max_weight': 0, 'minimum_excess': None}

    def visit(node, fixed):
        if 'prime' in node:
            p = node['prime']
            assert p in primes and p not in fixed and len(node['children']) == p
            stats['splits'] += 1
            for r, child in enumerate(node['children']):
                visit(child, {**fixed, p: r})
            return
        assert node['type'] == 'weights'
        pairs = node['sites']
        assert len({n for n, _ in pairs}) == len(pairs)
        for n, weight in pairs:
            assert type(n) is int and 1 <= n <= length
            assert type(weight) is int and weight > 0
            assert all(n % p != r for p, r in fixed.items())
        total = sum(weight for _, weight in pairs)
        capacity = 0
        for p in primes:
            if p in fixed:
                continue
            buckets = [0] * p
            for n, weight in pairs:
                buckets[n % p] += weight
            capacity += max(mass for r, mass in enumerate(buckets) if (p, r) not in excluded)
        assert total > capacity
        stats['leaves'] += 1
        stats['max_weight'] = max(stats['max_weight'], max(w for _, w in pairs))
        excess = total - capacity
        stats['minimum_excess'] = min(excess, stats['minimum_excess'] or excess)

    seen = set()
    for row in data['profiles']:
        profile = tuple(row['profile'])
        assert profile not in seen
        seen.add(profile)
        visit(row['tree'], dict(zip(primes[:3], profile, strict=True)))
    assert seen == set(product(parities, range(3), range(5)))
    assert all(stats[k] == expected[k] for k in stats)
    print(name, stats)


def verify_examples():
    examples = json.loads((ROOT / 'examples.json').read_text())
    assert tuple(examples['primes']) == FULL
    period = prod(FULL)
    assert period == int(examples['period'])
    starts = set()
    shapes = {}
    for row in examples['examples']:
        residues = row['residues']
        t = int(row['first_unit'])
        assert 0 <= t < period and t not in starts
        starts.add(t)
        for p, r in zip(FULL, residues, strict=True):
            assert 0 <= r < p and (t + r) % p == 0
        assert gcd(t, period) == gcd(t + 190, period) == 1
        assert all(gcd(t + i, period) > 1 for i in range(1, 190))
        old_units = [i for i in range(1, 190) if gcd(t + i, period // 73) == 1]
        assert old_units == row['old_unit_offsets'] and old_units[1] - old_units[0] == 146
        key = (old_units[0], old_units[1] - old_units[0], 190 - old_units[1])
        shapes[key] = shapes.get(key, 0) + 1
    assert shapes == {(34,146,10): 12, (10,146,34): 12}
    assert {(-t - 190) % period for t in starts} == starts
    print('distinct CRT starts', len(starts), 'old gap shapes', shapes)


if __name__ == '__main__':
    replay('upper', 190, FULL, [0])
    replay('one-survivor', 189, OLD + (191,), [0,1])
    replay('shape', 189, FULL, [0,1], ((73,10), (73,34)))
    verify_examples()
