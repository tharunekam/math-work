"""Controlled completed-subtree comparison of cheap global residue potentials."""
from pathlib import Path
import hashlib
import json
import time

from durable_sharp_v9_residue import Model
from sharp_model_base import LimitReached
from window_comparison import load

BASE = Path(__file__).resolve().parent


def main():
    arith = (BASE / 'SevenArith.snapshot.lean').read_text()
    inputs = [(mode, record['id'], record['subtree_nodes'], X, record['N'])
              for mode in ('five', 'seventeen', 'fermat257') for record, X in load(mode)]
    inputs += [('high', r['old_id'], r['old_nodes'], r['X'], r['N'])
               for r in json.loads((BASE / 'high_seed_comparison.json').read_text())['cases']]
    report = {'scope': 'Sixteen completed subtrees; arithmetic prototypes only',
              'lean_verified': False,
              'sources': {n: hashlib.sha256((BASE / n).read_bytes()).hexdigest()
                          for n in ('durable_sharp_v9_residue.py', 'sharp_model_base.py',
                                    'SevenArith.snapshot.lean', 'residue_potentials.json')},
              'cases': []}
    for mode, old_id, old_nodes, X, N in inputs:
        row = {'mode': mode, 'old_id': old_id, 'X': X, 'N': N,
               'old_nodes': old_nodes, 'runs': []}
        for modulus in (0, 15, 105, 165, 1155):
            model = Model(mode, arith, 2**21, 7, 16, 8, mode == 'high', True,
                          mersenne_odd_tail=True, mersenne_window=True,
                          reserved_none=mode == 'high', residue_modulus=modulus)
            model.cap = 4000
            started = time.monotonic()
            try:
                model.visit(X, N)
                status = 'complete_unverified'
            except LimitReached as exc:
                status = str(exc)
            row['runs'].append({'residue_modulus': modulus, 'nodes': model.nodes,
                                'seconds': time.monotonic() - started, 'status': status})
        report['cases'].append(row)
        (BASE / 'residue_potential_comparison.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({k: v for k, v in row.items() if k != 'X'}), flush=True)
    report['total_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'])
                                               for i in range(5)]
    report['fixed_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'] if c['mode'] != 'high')
                                               for i in range(5)]
    report['high_nodes_by_configuration'] = [sum(c['runs'][i]['nodes'] for c in report['cases'] if c['mode'] == 'high')
                                               for i in range(5)]
    (BASE / 'residue_potential_comparison.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
