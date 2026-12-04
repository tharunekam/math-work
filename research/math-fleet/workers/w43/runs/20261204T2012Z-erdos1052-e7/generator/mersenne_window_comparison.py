"""Source-bound comparison of the finite Mersenne-window tail proposal."""
from pathlib import Path
import hashlib
import json
import time

from durable_sharp_v5_mersenne import Model
from sharp_model_base import LimitReached
from window_comparison import load

BASE = Path(__file__).resolve().parent


def main():
    arith = (BASE / 'SevenArith.snapshot.lean').read_text()
    report = {'scope': 'Twelve completed subtrees; numerical certificate search only',
              'lean_verified': False,
              'sources': {n: hashlib.sha256((BASE / n).read_bytes()).hexdigest()
                          for n in ('durable_sharp_v5_mersenne.py', 'sharp_model_base.py',
                                    'SevenArith.snapshot.lean', 'window_comparison.py')},
              'cases': []}
    for mode in ('five', 'seventeen', 'fermat257'):
        for record, X in load(mode):
            row = {'mode': mode, 'old_id': record['id'], 'X': X,
                   'N': record['N'], 'old_nodes': record['subtree_nodes'], 'runs': []}
            for zero, window in ((False, False), (False, True), (True, False), (True, True)):
                model = Model(mode, arith, 2**21, 7, 16, 8, False, True, zero, True, window)
                model.cap = 2000
                started = time.monotonic()
                try:
                    model.visit(X, record['N'])
                    status = 'complete_unverified'
                except LimitReached as exc:
                    status = str(exc)
                row['runs'].append({'zero_mod5': zero, 'finite_mersenne_window': window,
                                    'nodes': model.nodes, 'seconds': time.monotonic() - started,
                                    'status': status})
            report['cases'].append(row)
            (BASE / 'mersenne_window_comparison.json').write_text(json.dumps(report, indent=2) + '\n')
            print(json.dumps({k: v for k, v in row.items() if k != 'X'}), flush=True)
    report['total_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'])
                                               for i in range(4)]
    (BASE / 'mersenne_window_comparison.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
