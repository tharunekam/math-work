"""High-only benchmark: the reserved seed is outside all pure-three bottoms."""
from pathlib import Path
import hashlib
import json
import time

from durable_sharp_v8_noslot import Model
from sharp_model_base import LimitReached

BASE = Path(__file__).resolve().parent


def main():
    old = json.loads((BASE / 'high_seed_comparison.json').read_text())
    arith = (BASE / 'SevenArith.snapshot.lean').read_text()
    report = {'scope': 'Four complete High subtrees with no seed in the known prefix',
              'lean_verified': False,
              'driver_sha256': hashlib.sha256((BASE / 'durable_sharp_v8_noslot.py').read_bytes()).hexdigest(),
              'input_sha256': hashlib.sha256((BASE / 'high_seed_comparison.json').read_bytes()).hexdigest(),
              'cases': []}
    for row in old['cases']:
        X, N = row['X'], row['N']
        case = {k: row[k] for k in ('old_id', 'old_nodes', 'X', 'N', 'initial_three_budget')}
        case['runs'] = []
        for none in (False, True):
            model = Model('high', arith, 2**21, 7, 16, 8, True, True,
                          mersenne_odd_tail=True, reserved_none=none)
            model.cap = 4000
            started = time.monotonic()
            try:
                model.visit(X, N)
                status = 'complete_unverified'
            except LimitReached as exc:
                status = str(exc)
            case['runs'].append({'reserved_none': none, 'nodes': model.nodes,
                                 'seconds': time.monotonic() - started, 'status': status})
        report['cases'].append(case)
        (BASE / 'high_noslot_comparison.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({k: v for k, v in case.items() if k != 'X'}), flush=True)
    report['total_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'])
                                               for i in range(2)]
    (BASE / 'high_noslot_comparison.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
