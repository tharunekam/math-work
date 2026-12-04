"""Exact completed-subtree comparison of multiplicative resource packing.

This is a bounded search diagnostic, not a formal verification receipt.
"""
from pathlib import Path
import hashlib
import json
import time

from durable_sharp_v6_packing import Model
from sharp_model_base import LimitReached
from window_comparison import load

BASE = Path(__file__).resolve().parent


def main():
    arith = (BASE / 'SevenArith.snapshot.lean').read_text()
    report = {'scope': 'Twelve completed subtrees; arithmetic prototypes only',
              'lean_verified': False,
              'sources': {n: hashlib.sha256((BASE / n).read_bytes()).hexdigest()
                          for n in ('durable_sharp_v6_packing.py', 'sharp_model_base.py',
                                    'SevenArith.snapshot.lean', 'window_comparison.py')},
              'cases': []}
    for mode in ('five', 'seventeen', 'fermat257'):
        for record, X in load(mode):
            row = {'mode': mode, 'old_id': record['id'], 'X': X,
                   'N': record['N'], 'old_nodes': record['subtree_nodes'], 'runs': []}
            for window, packing in ((16, False), (16, True), (256, False), (256, True)):
                model = Model(mode, arith, 2**21, 7, window, 8, False, True, False, True, True, packing)
                model.cap = 2000
                started = time.monotonic()
                try:
                    model.visit(X, record['N'])
                    status = 'complete_unverified'
                except LimitReached as exc:
                    status = str(exc)
                row['runs'].append({'window': window, 'terminal_packing': packing,
                                    'nodes': model.nodes, 'seconds': time.monotonic() - started,
                                    'status': status})
            report['cases'].append(row)
            (BASE / 'terminal_packing_comparison.json').write_text(json.dumps(report, indent=2) + '\n')
            print(json.dumps({k: v for k, v in row.items() if k != 'X'}), flush=True)
    report['total_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'])
                                               for i in range(4)]
    (BASE / 'terminal_packing_comparison.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
