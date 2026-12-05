"""Verify a downloaded W116 current-base primary artifact against the local immutable packet."""
import argparse
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE / 'verify.py'))
read, check, digest = (V[key] for key in ('read', 'check', 'digest'))
EXPECTED_LEAN = 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
PACKAGE_LIST_SHA256 = 'd23474e306c993a380abb4d5c729962624d26a227944f257adb904365912ae1d'
LABELS = ['reduction', 'H1', 'H2', 'H3', 'H4']

def validate_item(folder, row, spec, binding, workflow, run_id, attempt):
    record = read(folder / 'receipt.json')
    files = {p.name: p for p in folder.iterdir() if p.name != 'receipt.json'}
    names = {'candidate.lean', 'lint.json', 'lint-stderr.log', 'lint-exit-code.txt', 'stdout.log', 'stderr.log',
             'check.log', 'exit-code.txt', 'verdict.json', 'audit-exit-code.txt'}
    check(set(files) == names and all(p.is_file() and not p.is_symlink() for p in files.values()),
          f'Wrong primary output files at {folder.name}')
    check(record['raw_sha256'] == {k:digest(p.read_bytes()) for k,p in files.items()}, 'Raw file digests differ')
    for name in ['lint-exit-code.txt', 'exit-code.txt', 'audit-exit-code.txt']:
        check(files[name].read_bytes() == b'0\n', f'Nonzero or missing exit {folder.name}/{name}')
    for name in ['exit_code', 'audit_validation_exit']:
        check(type(record[name]) is int and record[name] == 0, f'Nonzero recorded exit {name}')
    check('audit_error' not in record, 'Independent validation reported an error')
    expected = {'working_directory':'checker', 'mode':'stock filesystem dependency staging', 'workflow_commit':workflow,
                'workflow_run':str(run_id), 'run_attempt':str(attempt), 'submission_commit':binding['head'],
                'base_commit':binding['base'], 'source':row, 'formal_conjectures':spec['formal_conjectures'],
                'mathlib':spec['mathlib'], 'lean':EXPECTED_LEAN}
    check(all(record.get(k) == v for k,v in expected.items()), f'Wrong run/checker/source binding for {folder.name}')
    argv = record['command']
    check(len(argv) == 4 and argv[:3] == ['bash','tools/check.sh',row['path']] and Path(argv[3]).is_absolute()
          and Path(argv[3]).parts[-3:] == ('results',folder.name,'verdict.json'), 'Wrong stock command or output location')
    candidate = files['candidate.lean'].read_bytes()
    check(len(candidate) == row['bytes'] and digest(candidate) == row['sha256'], 'Candidate bytes differ')
    raw = read(files['verdict.json']); lint = read(files['lint.json'])
    check(raw == record['verdict'], 'Raw verdict differs from the receipt')
    check(lint == {k:v for k,v in raw.items() if k not in ('verdict', 'reason', 'log')}, 'Raw lint bindings differ')
    check(not files['lint-stderr.log'].read_bytes(), 'Static gate emitted diagnostics')
    log = files['check.log'].read_bytes(); stdout = files['stdout.log'].read_bytes(); stderr = files['stderr.log'].read_bytes()
    check(len(log) == len(stdout) + len(stderr), 'Incomplete captured stream')
    if not stdout or not stderr:
        check(log == stdout + stderr, 'Combined stream differs from separate streams')
    audit = V['audit'](raw, row, log)
    check(record['audit'] == audit, 'Independent axiom report disagrees')
    return {'target':row['target'], 'theorem':row['theorem'], 'sha256':row['sha256'], 'axioms':audit['reported_axioms'],
            'stock_log_characters':len(raw['log']), 'exit_code':record['exit_code']}

def validate(results, workflow, run_id, attempt):
    check(re.fullmatch(r'[0-9a-f]{40}',workflow) and run_id > 0 and attempt > 0, 'Invalid immutable Actions identity')
    spec, binding, native = [read(HERE / p) for p in ('manifest.json','binding.json','native-smoke.json')]
    check(read(results / 'inputs.json') == {'binding':binding,'manifest':spec,'head_tree':native['tree']}, 'Wrong immutable inputs')
    diff = ''.join('A\t'+name+'\n' for name in sorted(r['path'] for r in spec['items'].values()))
    check((results / 'fork-diff.tsv').read_bytes() == diff.encode(), 'Branch diff must be the exact five additions')
    check((results / 'lean-version.txt').read_text().strip() == EXPECTED_LEAN, 'Wrong Lean binary')
    check(digest((results / 'packages.tsv').read_bytes()) == PACKAGE_LIST_SHA256, 'Wrong Lake package pins')
    check((results / 'summary.tsv').read_text() == ''.join(label+'\taccepted\n' for label in LABELS), 'Incomplete stock result summary')
    check(not (results / 'replay-list.txt').exists(), 'A primary result required a diagnostic replay')
    items = {l:validate_item(results/l, spec['items'][l], spec, binding, workflow, run_id, attempt) for l in LABELS}
    return {'workflow_commit':workflow, 'run':run_id, 'attempt':attempt, 'base':binding['base'], 'head':binding['head'], 'files':items}

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__); p.add_argument('results',type=Path); p.add_argument('--workflow',required=True)
    p.add_argument('--run-id',type=int,required=True); p.add_argument('--attempt',type=int,required=True)
    a=p.parse_args(); print(json.dumps(validate(a.results,a.workflow,a.run_id,a.attempt),sort_keys=True))
