"""Replay the force-index count and reimport its theorem roots in a fresh Lean process."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOTS = [
    'boundedChoices_length', 'forceIndices_length', 'boundedChoices_count_le',
    'forceIndices_count_le', 'belowCount_prefix', 'belowCount_binomial',
    'below_cutoff_by_arity', 'cutoff_closed_form', 'exact_degree_closed_form',
    'sixth_total', 'sixth_cumulative', 'sixth_low', 'sixth_high',
]
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
ORIGINALS = {
    'SixthRecursion': ['choices'],
    'DegreeExpansion': ['positiveOrders', 'boundedChoices'],
    'ForceExpansion': ['forceIndexEnumeration', 'forceIndices', 'forceIndices_eq'],
}


def compare_donor(source, donor):
    def declaration(text, name):
        mat = re.search(r'^((?:def|opaque|theorem) ' + name + r'\b[^\n]*(?:\n(?:  [^\n]+|\|[^\n]+))*)', text, re.M)
        if mat is None:
            raise ValueError(name)
        return ''.join(mat[1].replace('ℕ', 'Nat').replace('Type*', 'Type u').split())

    checked = {}
    for name, ds in ORIGINALS.items():
        raw = (donor / (name + '.lean')).read_bytes()
        for d in ds:
            assert declaration(raw.decode(), d) == declaration(source, d), d
        checked[name] = {'sha256': hashlib.sha256(raw).hexdigest(), 'declarations': ds}
    return checked


def run(lean, args, cwd, env, source=None):
    start = time.monotonic()
    p = subprocess.run([str(lean), '-j1', *args], cwd=cwd, env=env, input=source,
                       capture_output=True, text=True, check=True)
    log = p.stdout + p.stderr
    records = [json.loads(x) for x in log.splitlines() if x]
    assert all(r['severity'] == 'information' for r in records), records
    return round(time.monotonic()-start, 3), records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, required=True)
    parser.add_argument('--donor-modules', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean.resolve()
    src = Path(__file__).with_name('ForceIndexCensus.lean')
    raw = src.read_bytes()
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    assert PIN in version
    out = {'lean': version, 'source_bytes': len(raw), 'source_sha256': hashlib.sha256(raw).hexdigest()}
    if args.donor_modules:
        out['compared_donor_commit'] = '4929a3c843e8b8c2905581575d9d5644694e0c79'
        out['compared_donor_definitions'] = compare_donor(raw.decode(), args.donor_modules)
    with tempfile.TemporaryDirectory(dir=src.parent.resolve()) as tmp:
        tmpdir = Path(tmp)
        (tmpdir/src.name).write_bytes(raw)
        env = {**os.environ, 'LEAN_PATH': str(tmpdir)}
        out['compile_seconds'], _ = run(lean, ['--json', '-o', 'ForceIndexCensus.olean', src.name], tmpdir, env)
        audit = 'import ForceIndexCensus\n' + ''.join(
            '#print axioms EuclideanMidpointRigidity.Jet.ForceCensus.' + n + '\n' for n in ROOTS)
        out['fresh_seconds'], messages = run(lean, ['--json', '--stdin'], tmpdir, env, audit)
        assert len(messages) == len(ROOTS)
        out['root_axioms'] = {}
        for name, record in zip(ROOTS, messages):
            data = ' '.join(record['data'].split())
            assert '.ForceCensus.' + name + "'" in data
            if 'depends on axioms: [' in data:
                deps = data.rsplit('[', 1)[1].rstrip(']').split(', ')
                assert not set(deps) - {'propext', 'Classical.choice', 'Quot.sound'}
            else:
                assert 'does not depend on any axioms' in data, data
                deps = []
            out['root_axioms'][name] = deps
        out['verified_roots'] = len(ROOTS)
    out['mathematical_result'] = [
        'For n <= m and n <= arity+2, number of force indices of degree at most n plus n+1 equals 2^n.',
        'For n+1 satisfying those caps, number of force indices of precise degree n+1 plus 1 equals 2^n.',
        'At order 6 and arity 4 the expansion has 55980 indices, of which 57 survive through degree 6 and 55923 have higher degree.',
    ]
    args.output.write_text(json.dumps(out, ensure_ascii=False, indent=2)+'\n')
    print(out['source_sha256'], out['verified_roots'], out['compile_seconds'], out['fresh_seconds'])


if __name__ == '__main__':
    main()
