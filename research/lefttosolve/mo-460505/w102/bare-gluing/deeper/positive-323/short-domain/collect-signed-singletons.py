"""Collect single-orbit impossibilities from the verified cross-plane and hull certificates."""
import base64
import hashlib
import importlib.util
import json
from pathlib import Path
import zlib

HOME = Path(__file__).resolve().parent
ORDER = 2187
SIZE = (ORDER * ORDER + 7) // 8


def load(name):
    return json.loads((HOME / (name + '.json')).read_bytes())


def main():
    spec = importlib.util.spec_from_file_location('geometry', HOME / 'verify-physical-translated.py')
    geo = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(geo)
    direct = load('signed-plane-obstructions')['records']
    implications = load('signed-cross-plane-implications')['evidence']
    packages = load('signed-secondary-census')['records']
    physical = {r['id'] for r in load('signed-secondary-all-gluing')['records'] if r['physical_contradiction']}
    prior = bytearray(SIZE)
    sources = ('nonvector', 'bose', 'pencil', 'symmetric', 'implication', 'conditional')
    for name in [kind + '-forbidden-sums' for kind in sources] + ['peer-singleton-delta']:
        r = load(name)
        data = zlib.decompress(base64.b64decode(r['bitmask_zlib_base64']))
        assert len(data) == SIZE and hashlib.sha256(data).hexdigest() == r['bitmask_sha256']
        assert not any(a & b for a, b in zip(prior, data))
        prior = bytearray(a | b for a, b in zip(prior, data))
    candidates = {tuple(r['single_initial_hypothesis']): ['signed-plane-obstructions.json', i]
                  for i, r in enumerate(direct)}
    for i, r in enumerate(implications):
        d, t = r['initial_line']
        if r['outcome'] == 'known_nonlinearity':
            candidates[d, t] = ['signed-cross-plane-implications.json', i]
            continue
        new = [r['shared_geometry']['arms'][0], r['shared_geometry']['total']]
        for j, p in enumerate(packages):
            if p['initial_orbits'] == [new] and (p['direct_status'] or j in physical):
                candidates[tuple(new)] = ['signed-secondary-census.json', j]
                candidates[d, t] = ['signed-cross-plane-implications.json', i, 'signed-secondary-census.json', j]
    data = bytearray(SIZE)
    facts = []
    for (d, t), reason in sorted(candidates.items()):
        line = (0, d, geo.minus(t, d))
        arms = sorted({min(geo.minus(x, y), geo.minus(y, x)) for x in line for y in line if x != y})
        assert len(arms) == 3
        for a in arms:
            n = ORDER * a + t
            b = 1 << (n % 8)
            assert not (prior[n // 8] | data[n // 8]) & b
            data[n // 8] |= b
        facts.append({'representative': [d, t], 'arms': arms, 'evidence': reason})
    assert len(facts) == 21
    count = sum(x.bit_count() for x in prior)
    assert count == 394514
    result = {'sample': 323, 'baseline_cells': count, 'new_long_orbits': len(facts),
              'new_cells': 3 * len(facts), 'union_cells': count + 3 * len(facts),
              'bitmask_sha256': hashlib.sha256(data).hexdigest(),
              'bitmask_zlib_base64': base64.b64encode(zlib.compress(data, 9)).decode(), 'facts': facts}
    print(json.dumps(result, separators=(',', ':')))


if __name__ == '__main__':
    main()
