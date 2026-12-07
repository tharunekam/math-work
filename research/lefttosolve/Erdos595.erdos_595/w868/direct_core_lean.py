"""Trim the graph-native LRAT to the used graph clauses and reflect the proof in Lean."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from critical_rup_replay import clausewise, core_actions


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('metadata', type=Path)
    parser.add_argument('cnf', type=Path)
    parser.add_argument('proof', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--namespace', default='W868.Direct1234')
    opts = parser.parse_args()
    info = json.loads(opts.metadata.read_text())
    prefix = f'p cnf {info["variables"]} {len(info["rows"])}'
    inputs = [record['literals'] for record in info['rows']]
    expected = prefix + '\n' + ''.join(' '.join(map(str, (*row,0)))+'\n' for row in inputs)
    if expected.encode() != opts.cnf.read_bytes() or digest(opts.cnf) != info['dimacs_sha256']:
        raise ValueError('Metadata did not reproduce the exact CNF')
    with opts.proof.open() as read:
        rules = core_actions(read, len(inputs))
    used = sorted({i for _,ids in rules for i in ids if i < len(inputs)})
    leaves = [{'index':i, **info['rows'][i]} for i in used]
    counts = Counter(next(k for k in record if k not in ('index','literals','free_neighbors')) for record in leaves)
    core = {'case':info['case'], 'variables':info['variables'],'classes':info['classes'], 'representatives':info['representatives'],
            'dimacs_sha256':digest(opts.cnf), 'proof_sha256':digest(opts.proof), 'rup_steps':len(rules),
            'leaf_counts':counts, 'leaves':leaves}
    with opts.output.open('w') as out:
        out.write('module\nprelude\npublic import W868Draft.UnitPropagation\n\n@[expose] public section\n\n')
        out.write(f'namespace {opts.namespace}\n\nopen Std.Sat W868.UnitPropagation\n\n')
        out.write(f'/- Case {info["case"]}. DIMACS SHA-256 {digest(opts.cnf)}. LRAT SHA-256 {digest(opts.proof)}. -/\n\n')
        clausewise(out, inputs, [], rules, core_only=True)
        out.write(f'end {opts.namespace}\n\n#print axioms {opts.namespace}.no_assignment\n')
    opts.output.with_suffix('.leaves.json').write_text(json.dumps(core,indent=2)+'\n')
    print(f'{len(rules)} RUP steps, {len(leaves)} source clauses; {dict(counts)}; Lean SHA = {digest(opts.output)}')


if __name__ == '__main__':
    main()
