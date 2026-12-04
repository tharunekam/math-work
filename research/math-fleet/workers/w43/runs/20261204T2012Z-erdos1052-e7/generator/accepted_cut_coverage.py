"""Read-only coverage audit for accepted R2/R3 symbolic restrictions.

The restrictions are read from accepted primary Lean sources. This program only
measures where they would apply in frozen numerical prefixes; it does not prove
their integration with any checker.
"""
from pathlib import Path
from functools import lru_cache
import hashlib
import json

BASE = Path(__file__).resolve().parent
WORKSPACE = Path('/workspace/scratch/0cb2449a39b6')
TARGET = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2'
TRACK = {p: 1 << i for i, p in enumerate((5, 7, 11, 13, 1291, 10663))}
SUPPLIER = 1 << len(TRACK)
CORE = TRACK[13] | TRACK[1291] | TRACK[10663]


def prime_bits(p):
    return TRACK.get(p, 0) | (SUPPLIER if p > 7 and (p + 1) % 35 == 0 else 0)


def audit(directory):
    cp = directory / 'checkpoint.json'
    state = json.loads(cp.read_text())
    nodes = {}
    for ch in state['sealed_chunks']:
        path = directory / 'chunks' / ch['file']
        assert hashlib.sha256(path.read_bytes()).hexdigest() == ch['sha256']
        for line in path.read_text().splitlines():
            row = json.loads(line)
            nodes[row['id']] = row
    frames = {f['id']: f for f in state['frames']}
    all_nodes = nodes | frames
    mode = state['config']['mode']

    @lru_cache(None)
    def bits(i):
        if i in frames:
            b = 0
            for p in frames[i]['X']:
                b |= prime_bits(p)
            return b
        r = nodes[i]
        if r['parent'] is None:
            b = 0
            for p in state['initial_X']:
                b |= prime_bits(p)
            return b
        return bits(r['parent']) | prime_bits(r['incoming_prime'])

    @lru_cache(None)
    def rules(i):
        r, b = all_nodes[i], bits(i)
        out = []
        for p in (5, 7) + ((11,) if mode == 'five' else ()):
            if r['N'] > p and not b & TRACK[p]:
                out.append('missing_mandatory_' + str(p))
        if b & CORE == CORE:
            out.append('forbidden_13_1291_10663')
        if mode != 'five' and b & SUPPLIER:
            out.append('common_supplier_5_7')
        return tuple(out)

    counts, first_cuts = {}, []
    for i, r in all_nodes.items():
        rs = rules(i)
        for rule in rs:
            counts[rule] = counts.get(rule, 0) + 1
        if rs and (r['parent'] is None or not rules(r['parent'])):
            first_cuts.append({'id': i, 'incoming_prime': r['incoming_prime'], 'N': r['N'],
                               'rules': rs, 'closed_subtree_nodes': r.get('subtree_nodes'),
                               'is_pending_frame': i in frames})
    return {
        'directory': str(directory.relative_to(BASE)), 'mode': mode,
        'checkpoint_sha256': hashlib.sha256(cp.read_bytes()).hexdigest(),
        'visited_nodes_with_frames': len(all_nodes),
        'matched_nodes_by_rule': counts,
        'any_matched_nodes': sum(bool(rules(i)) for i in all_nodes),
        'first_cut_count': len(first_cuts),
        'first_cuts': sorted(first_cuts, key=lambda r: r['id']),
        'pending_path_rules': [{'id': f['id'], 'N': f['N'], 'rules': rules(f['id'])}
                               for f in state['frames'] if rules(f['id'])],
        'root_state': {k: state['frames'][0].get(k) for k in ('X', 'N', 'candidates')}
                      if state['frames'] else None,
    }


def main():
    source_paths = [WORKSPACE / 'lean-env/open-math-agents/reductions' / (TARGET + '.' + v + '.lean')
                    for v in ('R2', 'R3')]
    result = {
        'scope': 'Read-only coverage measurement; accepted source audit, not checker integration',
        'sources': [{'path': str(p), 'bytes': p.stat().st_size,
                     'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in source_paths],
        'cases': [],
    }
    for name in ('runs', 'runs_v3', 'runs_v4_both'):
        root = BASE / name
        if not root.exists():
            continue
        for directory in sorted(root.iterdir()):
            if (directory / 'checkpoint.json').exists():
                row = audit(directory)
                result['cases'].append(row)
                print(json.dumps({k: v for k, v in row.items() if k not in
                                  ('first_cuts', 'root_state', 'pending_path_rules')}), flush=True)
    (BASE / 'accepted_cut_coverage.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
