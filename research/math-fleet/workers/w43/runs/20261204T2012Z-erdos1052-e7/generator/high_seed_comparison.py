"""Compare the seed-singleton potential on complete High/no-seed-yet subtrees."""
from pathlib import Path
from functools import lru_cache
import hashlib
import json
import time

from durable_sharp_v7_seed import Model
from sharp_model_base import LimitReached

BASE = Path(__file__).resolve().parent


def main():
    directory = BASE / 'runs_v3/high'
    cp = json.loads((directory / 'checkpoint.json').read_text())
    records = {}
    for ch in cp['sealed_chunks']:
        p = directory / 'chunks' / ch['file']
        assert hashlib.sha256(p.read_bytes()).hexdigest() == ch['sha256']
        for line in p.read_text().splitlines():
            r = json.loads(line)
            records[r['id']] = r
    frames = {r['id']: r for r in cp['frames']}

    @lru_cache(None)
    def prefix(i):
        if i in frames:
            return frames[i]['X']
        r = records[i]
        return cp['initial_X'] if r['parent'] is None else [r['incoming_prime']] + prefix(r['parent'])

    choices = [r for r in records.values() if 80 <= r['subtree_nodes'] <= 300 and
               not any(p % 3 == 2 and p % 2097152 == 1 for p in prefix(r['id']))]
    assert len(choices) >= 4
    selected = []
    for target in (2500, 7500, 12500, 17500):
        eligible = [r for r in choices if all(r['id'] + r['subtree_nodes'] <= s['id'] or
                    s['id'] + s['subtree_nodes'] <= r['id'] for s in selected)]
        selected.append(min(eligible, key=lambda r: abs(r['id'] - target)))
    arith = (BASE / 'SevenArith.snapshot.lean').read_text()
    report = {'scope': 'Four complete High subtrees with no seed in the known prefix',
              'lean_verified': False,
              'driver_sha256': hashlib.sha256((BASE / 'durable_sharp_v7_seed.py').read_bytes()).hexdigest(),
              'input_checkpoint_sha256': hashlib.sha256((directory / 'checkpoint.json').read_bytes()).hexdigest(),
              'cases': []}
    for r in selected:
        X = prefix(r['id'])
        row = {'old_id': r['id'], 'old_nodes': r['subtree_nodes'], 'X': X,
               'N': r['N'], 'runs': []}
        for singleton in (False, True):
            model = Model('high', arith, 2**21, 7, 16, 8, True, True,
                          False, True, False, False, singleton)
            model.cap = 4000
            row['initial_three_budget'] = model.params(X)[3]
            started = time.monotonic()
            try:
                model.visit(X, r['N'])
                status = 'complete_unverified'
            except LimitReached as exc:
                status = str(exc)
            row['runs'].append({'reserved_singleton': singleton, 'nodes': model.nodes,
                                'seconds': time.monotonic() - started, 'status': status})
        report['cases'].append(row)
        (BASE / 'high_seed_comparison.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({k: v for k, v in row.items() if k != 'X'}), flush=True)
    report['total_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'])
                                               for i in range(2)]
    (BASE / 'high_seed_comparison.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
